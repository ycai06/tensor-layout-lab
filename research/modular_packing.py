"""Seek rational packing witnesses for lower bounds on unrestricted integer-affine dispatch."""
import argparse
from fractions import Fraction
import json
from pathlib import Path


def swizzle_samples(bits, height, width):
    p = 1 << bits
    return [(x, y, width*x+(y^(x%p))) for x in range(height) for y in range(width)]


def supports(points, modulus):
    """Group points by the constant coefficient forced at each pair of slope residues."""
    if type(modulus) is not int or modulus < 2:
        raise ValueError("Use a modulus of at least two")
    out = set()
    for u in range(modulus):
        for v in range(modulus):
            classes = {}
            for i, (x, y, a) in enumerate(points):
                d = (a-u*x-v*y) % modulus
                classes.setdefault(d, []).append(i)
            out.update(tuple(ids) for ids in classes.values())
    return out


def discover(bits, h, w, m):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    points = swizzle_samples(bits, h, w)
    subsets = sorted(supports(points, m))
    rows, cols = [], []
    for i, vs in enumerate(subsets):
        rows.extend([i]*len(vs))
        cols.extend(vs)
    a = coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(subsets), len(points))).tocsr()
    result = linprog(-np.ones(len(points)), A_ub=a, b_ub=np.ones(len(subsets)), method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    # Extract exact integer weights. Either rounding choice yields a certificate
    # once the actual largest modular-plane sum is recomputed in integer arithmetic.
    candidates = []
    for scale in (1, 2, 5, 10, 50, 1000, 10000):
        weights = [max(0, round(scale*v)) for v in result.x]
        cap = max(sum(weights[i] for i in ids) for ids in subsets)
        if cap:
            total = sum(weights)
            candidates.append(((total+cap-1)//cap, -sum(v != 0 for v in weights), -cap, weights))
    bound, _, neg_cap, weights = max(candidates)
    return {"bits": bits, "height": h, "width": w, "modulus": m,
            "samples": [[*pt, k] for pt, k in zip(points, weights, strict=True) if k],
            "max_plane_weight": -neg_cap, "total_weight": sum(weights), "certified_lower": bound,
            "fractional_optimum_approx": -result.fun, "modular_supports": len(subsets)}


def check(record):
    b, h, w, m = [record[k] for k in ("bits", "height", "width", "modulus")]
    if any(type(n) is not int or n < 1 for n in (b, h, w)) or m < 2:
        raise ValueError("Invalid swizzle domain")
    rows = record["samples"]
    if not rows or any(len(row) != 4 or any(type(x) is not int for x in row) for row in rows):
        raise ValueError("Invalid weighted observation")
    points, weights = [], []
    for x, y, address, weight in rows:
        if not (0 <= x < h and 0 <= y < w and weight > 0):
            raise ValueError("Invalid sample coordinate or weight")
        # Direct bit-field decomposition is independent of the discovery routine.
        period = 1 << b
        if address != w*x + (y//period)*period + (y%period ^ x%period):
            raise ValueError("Wrong swizzled address")
        points.append((x, y, address))
        weights.append(weight)
    maximum = max(sum(weights[i] for i in ids) for ids in supports(points, m))
    total = sum(weights)
    if (record["max_plane_weight"], record["total_weight"], record["certified_lower"]) != (
            maximum, total, (total+maximum-1)//maximum):
        raise ValueError("Claimed bound differs from exact modular recheck")
    return Fraction(total, maximum)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, default=2)
    p.add_argument("--height", type=int, required=True)
    p.add_argument("--width", type=int, required=True)
    p.add_argument("--modulus", type=int, required=True)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    r = discover(args.bits, args.height, args.width, args.modulus)
    check(r)
    if args.output:
        args.output.write_text(json.dumps(r, indent=2)+"\n")
    print(json.dumps({k:v for k,v in r.items() if k != "samples"}))
