"""Sufficient injectivity rules for fixed integer extents and strides."""
from math import gcd


def elimination_order(extents, strides, rule="combined"):
    """Return a proof order, or None when interval and lattice information run out.

    Dropping an axis only shrinks the feasible set of inner differences,
    since its span is nonnegative and all old common divisors still divide
    the remaining strides. Any locally justified choice is safe.
    """
    if len(extents) != len(strides) or any(n <= 0 for n in extents):
        raise ValueError("Expected matching strides and positive extents")
    if rule not in {"interval", "residue", "combined"}:
        raise ValueError("Unknown elimination rule")
    remaining = list(range(len(extents)))
    chosen = []
    while remaining:
        for axis in remaining:
            inner = [i for i in remaining if i != axis]
            span = sum((extents[i] - 1) * abs(strides[i]) for i in inner)
            spacing = gcd(*(strides[i] for i in inner))
            weight = abs(strides[axis])
            if extents[axis] == 1:
                break
            if weight == 0:
                continue
            if rule == "interval":
                if weight > span:
                    break
                continue
            # Zero spacing means the inner difference is exactly zero.
            if spacing == 0:
                break
            period = spacing // gcd(spacing, weight)
            if period >= extents[axis]:
                break
            if rule == "combined" and period * weight > span:
                break
        else:
            return None
        chosen.append(axis)
        remaining.remove(axis)
    return chosen
