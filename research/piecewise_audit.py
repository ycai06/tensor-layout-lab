"""Compare synthesis and its independent certificate checker with geometric exact set cover."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
from time import monotonic

from layoutlab.piecewise import artifact, synthesize, verify_certificate
from layoutlab.plane_oracle import check
from research.piecewise_cases import cases, swizzle


def random_case(rng):
    h, w = rng.randrange(1, 6), rng.randrange(1, 6)
    view = {"shape": [h, w], "strides": [rng.randrange(-5, 6), rng.randrange(-5, 6)],
            "offset": rng.randrange(-7, 8), "ops": []}
    shape = [h, w]
    if w % 2 == 0 and rng.randrange(2):
        view["ops"].append({"op": "swizzle", "axis": 1, "source": 0, "bits": 1})
    if rng.randrange(3) == 0:
        view["ops"].append({"op": "merge", "axis": 0})
        shape = [h*w]
    if rng.randrange(3) == 0:
        axis = rng.randrange(len(shape))
        view["ops"].append({"op": "mask", "predicate": ["=", ["mod", ["idx", axis], 3], rng.randrange(3)]})
    return {"check": "piecewise_affine", "layout": view,
            "periods": [rng.randrange(1, min(n, 3) + 1) for n in shape]}


def campaign(seed, count):
    rng = random.Random(seed)
    counts = Counter()
    for _ in range(count):
        spec = random_case(rng)
        truth = check(spec, {})
        cert = synthesize(spec)
        verify_certificate(spec, cert)
        value = len(cert["formulas"]) if cert["status"] == "optimal" else None
        if value != truth["minimum"]:
            raise AssertionError((spec, truth, cert))
        counts[str(value)] += 1
    return {"seed": seed, "cases": count, "minima": dict(counts)}


def grid():
    table = []
    for bits, w in [(1, 2), (1, 4), (2, 4), (2, 8)]:
        for h in range(1, 2*(1 << bits) + 1):
            spec = swizzle(h, bits, w)
            res = check(spec, {})
            cert = synthesize(spec)
            verify_certificate(spec, cert)
            if len(cert["formulas"]) != res["minimum"]:
                raise AssertionError(spec)
            arbitrary = check(spec, {}, True)
            if arbitrary and arbitrary["minimum"] > res["minimum"]:
                raise AssertionError("Freeing the dispatch increased the optimum")
            table.append({"bits": bits, "height": h, "width": w, "residue": res, "arbitrary": arbitrary})
    return table


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--count", type=int, default=200)
    p.add_argument("--seed", type=int, default=72563)
    p.add_argument("--evidence", type=Path)
    p.add_argument("--replay", action="store_true")
    p.add_argument("--cvc5", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    start = monotonic()
    report = {"random": campaign(args.seed, args.count), "grid": grid()}
    if args.evidence:
        if not args.replay:
            args.evidence.mkdir(parents=True, exist_ok=True)
        report["selected"] = {}
        for name, s in cases().items():
            c, qs = artifact(s, args.evidence / name, args.replay, 5000, args.cvc5)
            report["selected"][name] = {"status": c["status"], "minimum": len(c.get("formulas", []))
                                        if c["status"] == "optimal" else None, "queries": len(qs),
                                        "required": len(c.get("required", [])), "observations": len(c["samples"])}
    report["seconds"] = monotonic() - start
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k:v for k,v in report.items() if k != "grid"}, indent=2))
