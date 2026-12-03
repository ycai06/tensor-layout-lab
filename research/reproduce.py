"""Replay the archived investigation from the project root, writing new results separately."""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
REPORTS = ROOT / "reports"


def read(path):
    return json.loads(path.read_text())


def same(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label} differs from reference: {actual!r} != {expected!r}")


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def command(args, cwd=ROOT):
    p = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{args} exited with {p.returncode}\n{p.stdout[-8000:]}")
    return p.stdout


def generic_archives(cvc5=None):
    from layoutlab.replay import replay
    from research.evidence_audit import cases
    from research.reshape_cases import symbolic

    groups = {"smt-audit": cases(), "reshape-evidence": symbolic(),
              "paged-evidence": ["missing-page", "retained-read", "shared-full", "symbolic-shared", "symbolic-two-appends"]}
    archives = [REPORTS / "tail-lane"]
    for group, names in groups.items():
        same({p.name for p in (REPORTS / group).iterdir() if p.is_dir()}, set(names), group)
        for name in sorted(names):
            d = REPORTS / group / name
            if isinstance(names, dict):
                same(read(d / "spec.json"), names[name], str(d))
            archives.append(d)
    verdicts, checks = Counter(), Counter()
    for d in archives:
        r = replay(d, cvc5=cvc5)
        if r["replay"] != "verified":
            raise ValueError(f"{d.name} replay was {r['replay']}")
        verdicts[r["archived_status"]] += 1
        checks.update(q.get("cvc5", q["regenerated"]) for q in r["queries"])
    return {"archives": len(archives), "verdicts": dict(verdicts), "query_outcomes": dict(checks)}


def affine_archives(cvc5=None):
    from layoutlab.affine_fit import artifact
    from research.affine_cases import cases
    counts = Counter()
    queries = Counter()
    for name, spec in cases().items():
        r, qs = artifact(spec, REPORTS / "affine" / name, True, 5000, cvc5)
        counts[r["status"]] += 1
        queries.update(q.get("cvc5", q["z3"]) for q in qs)
    return {"cases": dict(counts), "queries": dict(queries)}


def piecewise_archives(cvc5=None):
    from layoutlab.piecewise import artifact
    from research.piecewise_cases import cases
    counts, queries = Counter(), Counter()
    for name, spec in cases().items():
        cert, qs = artifact(spec, REPORTS / "piecewise" / name, True, cvc5=cvc5)
        counts[cert["status"]] += 1
        queries.update(q["expected"] for q in qs)
    return {"cases": dict(counts), "queries": dict(queries)}


def core():
    from research import affine_audit, bit_audit, differential, footprint_differential, reshape_audit
    out = command([sys.executable, "-m", "unittest", "discover", "-s", "tests", "-v"])
    yield "unit_tests", out.strip().splitlines()[-3:]
    yield "generic_evidence", generic_archives()
    yield "affine_evidence", affine_archives()
    yield "piecewise_evidence", piecewise_archives()
    for name, call in [
        ("differential-4729", lambda: differential.campaign(4729, 300)),
        ("byte-differential-7629", lambda: footprint_differential.campaign(7629, 350)),
        ("bit-audit-3942", lambda: bit_audit.campaign(3942)),
        ("reshape-audit", lambda: reshape_audit.study(50471, 4000)),
    ]:
        actual = call()
        expected = read(REPORTS / (name + ".json"))
        same(actual, {k: expected[k] for k in actual}, name)
        yield name, actual
    fit = affine_audit.campaign(86107, 300)["campaign"]
    previous = read(REPORTS / "affine-audit.json")["campaign"]
    for k in ("cases", "live_observations", "proved", "impossible"):
        same(fit[k], previous[k], f"affine {k}")
    yield "affine-audit", fit
    from research.piecewise_audit import campaign, grid
    original = read(REPORTS / "piecewise-audit.json")
    random_results = campaign(72563, 200)
    same(random_results, original["random"], "piecewise random cases")
    measured = grid()
    same(measured, original["grid"], "small XOR grids")
    yield "piecewise-audit", {"random": random_results, "exhaustive_rectangles": len(measured)}
    from research.periodic_extrema_audit import audit as periodic_audit
    periodic = periodic_audit(672431, 500)
    same(periodic, read(REPORTS / "periodic-extrema.json"), "periodic extrema")
    yield "periodic-extrema", periodic


def proofs():
    import re
    from graphlib import TopologicalSorter

    libraries = {p.stem: p for p in (ROOT / "proofs").glob("*.v")}
    cases = sorted(REPORTS.rglob("Instance.v"))
    manifest = read(ROOT / "research" / "proof_inventory.json")
    same(sorted(libraries), manifest["libraries"], "proof libraries")
    same([str(p.relative_to(REPORTS)) for p in cases], manifest["cases"], "archived theorems")
    def deps(p):
        return [n for words in re.findall(r"From LayoutLab Require Import ([\w ]+)\.", p.read_text())
                for n in words.split()]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        tool = str(ROOT / "scripts" / "coq")
        modules = []
        def compile_module(path, module):
            dest = work / (module + ".v")
            shutil.copyfile(path, dest)
            log = command([tool, "coqc", "-Q", ".", "LayoutLab", dest.name], work)
            if "Axioms:" in log:
                raise ValueError(f"Printed theorem depends on axioms in {path}")
            modules.append("LayoutLab." + module)
            return {"sha256": file_hash(path), "closed_statements_printed": log.count("Closed under the global context")}
        libraries_checked = {}
        for name in TopologicalSorter({n: deps(p) for n, p in libraries.items()}).static_order():
            libraries_checked[name] = compile_module(libraries[name], name)
        yield "libraries_compiled", libraries_checked
        archived = {}
        for i, path in enumerate(cases):
            for lib in path.parent.glob("*.v"):
                if lib != path:
                    same(file_hash(lib), file_hash(libraries[lib.stem]), str(lib))
            archived[str(path.relative_to(REPORTS))] = compile_module(path, f"Archive{i:03}")
        yield "archives_compiled", archived
        command([tool, "coqchk", "-silent", "-Q", ".", "LayoutLab", *modules], work)
        yield "kernel_checked", {"libraries": len(libraries), "archives": len(archived),
                                 "coq": command([tool, "coqc", "--version"]).strip()}


def solvers():
    cvc5 = str(ROOT / "scripts" / "cvc5")
    yield "cvc5", command([cvc5, "--version"]).splitlines()[0]
    yield "generic_evidence", generic_archives(cvc5)
    yield "affine_evidence", affine_archives(cvc5)
    yield "piecewise_evidence", piecewise_archives(cvc5)


def extended():
    from layoutlab.paged_repair_cert import replay as replay_repair
    from layoutlab.shufflecert import replay as replay_shuffle
    from research import ptx_audit, ptx_ownership, ring_audit, symbolic_holdout
    cvc5 = str(ROOT / "scripts/cvc5")
    for directory, checker, expected in [
        ("warp", replay_shuffle, {"broadcast","receiver-contention","relayed-contention","replicated-choice",
            "sender-deficit","transpose2","transpose4","transpose8","triton-lane-swap","triton-replica-selection"}),
        ("paged-repairs", replay_repair, {"move-short-reader","pack-independent-appends","separate-page",
            "share-one-copy","three-writers-one-lease","three-writers-two-leases"}),
    ]:
        paths = sorted((REPORTS / directory).iterdir())
        same({p.name for p in paths}, expected, directory)
        results = {p.name: checker(p, cvc5) for p in paths}
        if not all(r["verified"] for r in results.values()):
            raise ValueError(f"Unverified {directory} optimum")
        yield directory, results
    yield "ring", ring_audit.audit(REPORTS / "shared/ring", True, cvc5)
    ptx = REPORTS / "ptx/layout.ptx"
    yield "ptx_trace", ptx_audit.audit(ptx,REPORTS / "ptx/evidence",True,cvc5,2500,None)
    yield "ptx_ownership", ptx_ownership.audit(ptx,REPORTS / "ptx/ownership",True,cvc5,2500)
    actual = symbolic_holdout.campaign(984631, 800, True)
    expected = read(REPORTS / "symbolic-holdout.json")
    for k in ("specifications", "finite_oracle", "isl", "smt"):
        same(actual[k], expected[k], k)
    yield "symbolic_domains", actual
    from research.guard_slack_audit import audit as slack_audit
    result = slack_audit(566093, 160)
    same(result, read(REPORTS / "guard-slack-audit.json"), "integer face split")
    yield "guard_slacks", result["counts"]


def device():
    from research import piecewise_device, ptx_device, ptx_store_counts, ring_device, shared_device
    ptx = (REPORTS / "ptx" / "layout.ptx").read_bytes()
    controls = read(REPORTS / "ptx/evidence/controls.json")
    for name, actual in [
        ("piecewise-device/device", lambda: piecewise_device.audit((REPORTS / "piecewise-device/kernels.ptx").read_bytes(), REPORTS / "piecewise")),
        ("ptx/device", lambda: ptx_device.audit(ptx, controls)),
        ("ptx/store-counts", lambda: ptx_store_counts.audit(ptx.decode())),
        ("shared/device", lambda: shared_device.audit((REPORTS / "shared/pipeline.ptx").read_bytes())),
        ("shared/optimized-device", lambda: ring_device.audit((REPORTS / "shared/optimized.ptx").read_bytes())),
    ]:
        r = actual()
        original = read(REPORTS / (name + ".json"))
        for k in r.keys() - {"device", "driver_version"}:
            same(r[k], original[k], f"{name} {k}")
        yield name, r


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    from research.regenerate_proofs import campaign as regenerate
    routes = {"core": core, "proofs": proofs, "solvers": solvers, "device": device, "regenerate": regenerate, "extended": extended}
    ap.add_argument("profile", choices=routes)
    ap.add_argument("--output", type=Path, help="Write a new JSON result including timings and any failure")
    args = ap.parse_args()
    if Path.cwd() != ROOT:
        ap.error("Run from the project root")
    if args.output and args.output.exists():
        ap.error("Choose a new output path")
    if not __debug__:
        ap.error("Run with Python assertions enabled")
    started = time.monotonic()
    report = {"profile": args.profile, "python": platform.python_version(), "z3_solver": version("z3-solver"),
              "steps": {}}
    result = 0
    try:
        previous = started
        for step, data in routes[args.profile]():
            now = time.monotonic()
            report["steps"][step] = {"seconds": round(now - previous, 3), "result": data}
            previous = now
            print(f"Checked {step}", flush=True)
        report["status"] = "passed"
    except Exception as e:
        report.update(status="failed", error=str(e))
        print(str(e), file=sys.stderr)
        result = 1
    report["seconds"] = round(time.monotonic() - started, 3)
    if args.output:
        with args.output.open("x") as f:
            json.dump(report, f, indent=2)
            f.write("\n")
    else:
        print(json.dumps(report, indent=2))
    return result


if __name__ == "__main__":
    sys.exit(main())
