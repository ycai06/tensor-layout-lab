"""Independent finite exact cover by integral planes for unmasked or guarded 1D/2D grids."""
from functools import lru_cache
from itertools import combinations
from math import gcd

from .oracle import enumerate_view


def line_formula(p, q):
    x, y, a = p
    dx, dy, da = (v - w for v, w in zip(q, p, strict=True))
    g = gcd(dx, dy)
    if da % g:
        return None
    if dy == 0:
        u, v = da // dx, 0
    else:
        # Solve (dx/g)*u = da/g modulo abs(dy/g) using Python's modular inverse.
        modulus = abs(dy // g)
        u = 0 if modulus == 1 else (da // g) * pow(dx // g, -1, modulus) % modulus
        v = (da - dx * u) // dy
    return a - x * u - y * v, u, v


def triangle_formula(p, q, r):
    x, y, a = p
    dx, dy, da = (v - w for v, w in zip(q, p, strict=True))
    ex, ey, ea = (v - w for v, w in zip(r, p, strict=True))
    det = dx * ey - dy * ex
    if not det:
        return None
    u, ur = divmod(da * ey - dy * ea, det)
    v, vr = divmod(dx * ea - da * ex, det)
    return None if ur or vr else (a - x * u - y * v, u, v)


def supporting_planes(points):
    formulas = {(a, 0, 0) for _, _, a in points}
    formulas.update(line_formula(*pair) for pair in combinations(points, 2))
    formulas.update(triangle_formula(*triple) for triple in combinations(points, 3))
    formulas.discard(None)
    return sorted(formulas)


def minimum(points, keys):
    """Every key selects one formula. Equal keys must use the same formula."""
    if not points:
        return {"minimum": 0, "formulas": [], "states": 0, "supports": 0}
    groups = {}
    for point, key in zip(points, keys, strict=True):
        groups.setdefault(key, []).append(point)
    candidates = {}
    for f in supporting_planes(points):
        d, u, v = f
        bits = 0
        for i, group in enumerate(groups.values()):
            if all(d + u * x + v * y == a for x, y, a in group):
                bits |= 1 << i
        if bits:
            candidates.setdefault(bits, f)
    # Dropping a dominated subset preserves the optimum since adding coverage is free.
    maximal = []
    for bits in sorted(candidates, key=int.bit_count, reverse=True):
        if not any(bits & other == bits for other in maximal):
            maximal.append(bits)
    options = [[b for b in maximal if b >> i & 1] for i in range(len(groups))]
    if any(not opts for opts in options):
        return {"minimum": None, "formulas": [], "states": 0, "supports": len(maximal)}

    universe = (1 << len(groups)) - 1
    def greedy(remaining):
        picked = []
        while remaining:
            mask = max(maximal, key=lambda m: (remaining & m).bit_count())
            picked.append(mask)
            remaining &= ~mask
        return tuple(picked)

    @lru_cache(maxsize=None)
    def within(uncovered, budget):
        if not uncovered:
            return ()
        if budget == 0:
            return None
        needed = uncovered.bit_count()
        gains = {m: (uncovered & m).bit_count() for m in maximal}
        largest = max(gains.values())
        if largest * budget < needed:
            return None
        if largest == needed:
            return (next(m for m, k in gains.items() if k == largest),)
        # Any first set that leaves more than (budget-1)*largest uncovered
        # points fails even if every remaining set covers as much as possible.
        eligible = {m for m, k in gains.items() if needed-k <= (budget-1)*largest}
        available = min(([m for m in opts if m in eligible] for i, opts in enumerate(options)
                         if uncovered >> i & 1), key=len)
        for mask in sorted(available, key=gains.get, reverse=True):
            tail = within(uncovered & ~mask, budget-1)
            if tail is not None:
                return (mask,) + tail
        return None

    plan = greedy(universe)
    initial = (len(groups) + max(m.bit_count() for m in maximal) - 1) // max(m.bit_count() for m in maximal)
    for budget in range(initial, len(plan)):
        smaller = within(universe, budget)
        if smaller is not None:
            plan = smaller
            break
    return {"minimum": len(plan), "formulas": [list(candidates[m]) for m in plan],
            "states": within.cache_info().currsize, "supports": len(maximal)}


def check(spec, params, arbitrary=False):
    tab = enumerate_view(spec["layout"], params)
    rank = len(tab.shape)
    if rank not in (1, 2) or len(spec["periods"]) != rank or "features" in spec:
        raise ValueError("Plane oracle covers one or two axes and the standard affine features")
    points, keys = [], []
    for idx, (_, address) in tab.cells.items():
        x, y = (0, idx[0]) if rank == 1 else idx
        points.append((x, y, address))
        keys.append(tuple(idx) if arbitrary else tuple(j % p for j, p in zip(idx, spec["periods"], strict=True)))
    return minimum(points, keys)
