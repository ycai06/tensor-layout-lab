"""Find a minimum set of integer affine formulas selected by output-index residues."""
import argparse
from itertools import product
import json
from math import prod
from pathlib import Path
import tempfile

import z3

from . import affine_fit
from .integer_fit import dot
from .layout import compile_layout, expression, fields
from .replay import query_signature, secondary
from .verify import Investigation, Result, coordinates, number


class Unresolved(Exception):
    """An incomplete decision procedure cannot certify this instance."""


class Problem:
    def __init__(self, spec, timeout):
        fields(spec, ("check", "layout", "periods"), ("parameters", "where", "features"))
        if spec["check"] != "piecewise_affine":
            raise ValueError("Expected piecewise_affine")
        self.spec = spec
        self.inv = Investigation(spec.get("parameters", {}), timeout, spec.get("where", []))
        self.layout = compile_layout(spec["layout"], self.inv.env)
        self.x, self.box = coordinates("index", self.layout.shape)
        self.periods = spec["periods"]
        if (not isinstance(self.periods, list) or len(self.periods) != len(self.x)
                or any(type(p) is not int or p < 1 for p in self.periods)):
            raise ValueError("Specify one positive integer period per output axis")
        if prod(self.periods) > 128:
            raise Unresolved("The dispatcher exceeds the 128-residue analysis limit")
        self.residues = list(product(*(range(p) for p in self.periods)))
        self.features = affine_fit.terms(spec, len(self.x))
        self.width = len(self.features)
        self.a = [expression(f["scale"], self.inv.env) * (1 if f["axis"] is None else self.x[f["axis"]])
                  for f in self.features]
        self.live, self.address = self.layout.index(self.x)
        valid = self.inv.validate(self.layout.requirements)
        if valid is not None:
            if valid.status == "unknown":
                raise Unresolved(valid.reason)
            raise ValueError(valid.reason)

    def bucket(self, index):
        k = 0
        for x, p in zip(index, self.periods, strict=True):
            k = k * p + x % p
        return k

    def guarded(self, residue):
        ops = list(self.spec["layout"].get("ops", []))
        for j, (p, r) in enumerate(zip(self.periods, residue, strict=True)):
            if p > 1:
                ops.append({"op": "mask", "predicate": ["=", ["mod", ["idx", j], p], r]})
        result = {k: v for k, v in self.spec.items() if k != "periods"}
        result.update(check="affine_fit", layout=dict(self.spec["layout"], ops=ops))
        return result

    def live_point(self):
        m = self.inv.search("live", z3.And(self.box, self.live))
        if isinstance(m, Result):
            raise Unresolved(m.reason)
        if m is None:
            return None
        return self.inv.witness(m) | {"index": [number(m, x) for x in self.x],
                                    "address": number(m, self.address), "storage": self.layout.storage,
                                    "feature_values": [number(m, v) for v in self.a]}


def holds(rows, coefficients):
    return all(dot(a, coefficients) == b for a, b in rows)


def unknown_vector(prefix, width):
    return [z3.Int(f"{prefix}_{j}") for j in range(width)]


def satisfies(rows, c):
    return z3.And(*(dot(a, c) == b for a, b in rows)) if rows else z3.BoolVal(True)


def cover_constraints(bins, vectors):
    if not bins or not vectors:
        return z3.BoolVal(not bins)
    return z3.And(*(z3.Or(*(satisfies(rows, c) for c in vectors)) for rows in bins))


def choose_extra(bins, width, timeout):
    """Fit the remaining bins jointly. Every positive answer supplies actual coefficients."""
    if not bins:
        return []
    for k in range(1, len(bins) + 1):
        zs = [unknown_vector(f"piece_{i}", width) for i in range(k)]
        solver = z3.Solver()
        solver.set(timeout=timeout)
        solver.add(cover_constraints(bins, zs))
        # One fitting vector covers the first bin, so label such a vector zero.
        solver.add(satisfies(bins[0], zs[0]))
        verdict = solver.check()
        if verdict == z3.unknown:
            raise Unresolved("Minimum-cover search: " + solver.reason_unknown())
        if verdict == z3.sat:
            return [[number(solver.model(), v) for v in vec] for vec in zs]
    raise AssertionError("Individually feasible bins should admit separate formulas")


def sample_bins(problem, samples):
    bins = [[] for _ in problem.residues]
    for row in samples:
        a, b = affine_fit.observations(problem.spec, row, problem.features)
        bins[problem.bucket(row["index"])].append((a, b))
    return bins


def synthesize(spec, timeout=5000):
    problem = Problem(spec, timeout)
    first = problem.live_point()
    if first is None:
        return {"status": "optimal", "formulas": [], "assignment": [], "required": [], "samples": []}
    samples = [first]
    required = {}
    for i, r in enumerate(problem.residues):
        result, _ = affine_fit.solve(problem.guarded(r), timeout)
        if result["status"] == "unknown":
            raise Unresolved(f"Residue {r}: " + result["reason"])
        if result["status"] == "impossible":
            return {"status": "impossible", "bucket": i, "samples": result["samples"]}
        if result["status"] != "proved":
            raise ValueError(str(result))
        for row in result["samples"]:
            if row != first:
                samples.append(row)
        if not result["free_directions"] and (result["samples"] or i == problem.bucket(first["index"])):
            required.setdefault(tuple(result["base"]), i)
    bins = sample_bins(problem, samples)
    fixed = list(map(list, required))
    extra = choose_extra([rows for rows in bins if rows and not any(holds(rows, c) for c in fixed)],
                         problem.width, timeout)
    formulas = fixed + extra
    return {"status": "optimal", "formulas": formulas,
            "assignment": [next(i for i, c in enumerate(formulas) if holds(rows, c)) for rows in bins],
            "required": [{"bucket": i, "formula": list(c)} for c, i in required.items()],
            "samples": samples}


def verify_certificate(spec, cert, timeout=5000):
    """Verify just the final certificate. This path never calls the synthesis or integer elimination."""
    p = Problem(spec, timeout)
    bins = sample_bins(p, cert["samples"])
    queries = list(p.inv.queries)

    def unsat(name, claim, domain=()):
        s = z3.Solver()
        s.set(timeout=timeout)
        s.add(*domain, claim)
        ans = s.check()
        queries.append({"name": name, "outcome": str(ans), "smt2": s.to_smt2()})
        if ans == z3.unknown:
            raise Unresolved(name + ": " + s.reason_unknown())
        if ans == z3.sat:
            raise ValueError(f"Counterexample to {name}: {s.model()}")

    def index(i, n):
        return type(i) is int and 0 <= i < n

    def vector(v):
        return isinstance(v, list) and len(v) == p.width and all(type(x) is int for x in v)

    if cert["status"] == "impossible":
        fields(cert, ("status", "bucket", "samples"))
        b = cert["bucket"]
        if not index(b, len(bins)) or sum(map(len, bins)) != len(bins[b]) or not bins[b]:
            raise ValueError("Obstruction must use live samples from a single residue")
        unsat("no_formula", satisfies(bins[b], unknown_vector("c", p.width)))
        return queries

    fields(cert, ("status", "formulas", "assignment", "required", "samples"))
    if cert["status"] != "optimal":
        raise ValueError("Expected a resolved certificate")
    formulas, assignment, required = (cert[k] for k in ("formulas", "assignment", "required"))
    if not isinstance(formulas, list) or not all(vector(v) for v in formulas):
        raise ValueError("Invalid coefficient list")
    if not formulas:
        if assignment or required or cert["samples"]:
            raise ValueError("The empty cover has no assignments, requirements or live observations")
        unsat("empty_view", z3.And(p.box, p.live), p.inv.constraints)
        return queries
    if (not cert["samples"] or not isinstance(assignment, list) or len(assignment) != len(bins)
            or any(not index(i, len(formulas)) for i in assignment)):
        raise ValueError("Expected a live observation and a total residue dispatch table")
    for i, (r, rows, which) in enumerate(zip(p.residues, bins, assignment, strict=True)):
        c = formulas[which]
        if not holds(rows, c):
            raise ValueError("Assigned formula fails a concrete observation")
        selector = [x % m == v for x, m, v in zip(p.x, p.periods, r, strict=True) if m > 1]
        unsat(f"upper_{i}", z3.And(p.box, p.live, *selector, dot(p.a, c) != p.address), p.inv.constraints)
    fixed = []
    for item in required:
        fields(item, ("bucket", "formula"))
        b, c = item["bucket"], item["formula"]
        if (not index(b, len(bins)) or not bins[b] or not vector(c) or c in fixed or c not in formulas
                or not holds(bins[b], c)):
            raise ValueError("Invalid mandatory coefficient vector")
        z = unknown_vector("unique", p.width)
        differs = z3.Or(*(a != v for a, v in zip(z, c))) if z else z3.BoolVal(False)
        unsat(f"mandatory_{b}", z3.And(satisfies(bins[b], z), differs))
        fixed.append(c)
    remaining = [rows for rows in bins if rows and not any(holds(rows, c) for c in fixed)]
    cheaper = len(formulas) - len(fixed) - 1
    if cheaper >= 0:
        z = [unknown_vector(f"alternative_{i}", p.width) for i in range(cheaper)]
        unsat("fewer_formulas", cover_constraints(remaining, z))
    return queries


def artifact(spec, dest, replay=False, timeout=5000, cvc5=None):
    if replay:
        same_spec = json.loads((dest / "spec.json").read_text())
        if same_spec != spec:
            raise ValueError("Changed piecewise specification")
        cert = json.loads((dest / "certificate.json").read_text())
    else:
        if dest.exists():
            raise ValueError("Choose a new evidence directory")
        cert = synthesize(spec, timeout)
    queries = verify_certificate(spec, cert, timeout)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        work = Path(tmp) / "bundle"
        work.mkdir()
        manifest = []
        for i, q in enumerate(queries):
            file = f"{i:03}-{q['name']}.smt2"
            entry = {"file": file, "expected": q["outcome"]}
            if replay:
                stored = (dest / file).read_text()
                if query_signature(stored) != query_signature(q["smt2"]):
                    raise ValueError("Changed piecewise query")
            else:
                stored = q["smt2"]
                (work / file).write_text(stored)
            if cvc5:
                verdict, detail = secondary(stored, timeout, cvc5)
                if verdict == "unknown":
                    raise Unresolved(f"cvc5 could not verify {file}: {detail}")
                if verdict != q["outcome"]:
                    raise ValueError(f"Solver disagreement on {file}: {verdict} {detail}")
            manifest.append(entry)
        if replay:
            if manifest != json.loads((dest / "queries.json").read_text()):
                raise ValueError("Changed piecewise query manifest")
            if {r["file"] for r in manifest} != {f.name for f in dest.glob("*.smt2")}:
                raise ValueError("Orphan or missing piecewise query")
        else:
            for name, obj in (("spec", spec), ("certificate", cert), ("queries", manifest)):
                (work / (name + ".json")).write_text(json.dumps(obj, indent=2) + "\n")
            work.rename(dest)
    return cert, manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spec", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--timeout-ms", type=int, default=5000)
    parser.add_argument("--cvc5", type=Path)
    args = parser.parse_args()
    try:
        result, qs = artifact(json.loads(args.spec.read_text()), args.directory, args.replay,
                              args.timeout_ms, args.cvc5)
    except Unresolved as e:
        print(json.dumps({"status": "unknown", "reason": str(e)}))
        raise SystemExit(3)
    print(json.dumps({"status": result["status"], "formulas": result.get("formulas"), "queries": len(qs)}))
