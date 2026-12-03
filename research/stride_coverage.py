"""Exhaustive, axis-order canonicalized comparison of sufficient alias checks."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement, product
import json
from math import prod
from pathlib import Path

from layoutlab.lattice import elimination_order


def audit(rank, max_extent, max_stride):
    counts = Counter()
    examples = {}
    # Reflecting an axis negates its stride and translates every address by
    # a constant. Axis permutations also preserve injectivity. Keep a single
    # representative per unsigned, unordered multiset of (extent,stride).
    choices = list(product(range(2, max_extent + 1), range(max_stride + 1)))
    for axes in combinations_with_replacement(choices, rank):
        shape, strides = zip(*axes)
        addresses = {sum(i * s for i, s in zip(point, strides, strict=True))
                     for point in product(*(range(n) for n in shape))}
        injective = len(addresses) == prod(shape)
        accepted = {rule for rule in ("interval", "residue", "combined")
                    if elimination_order(shape, strides, rule) is not None}
        if accepted and not injective:
            raise AssertionError((axes, accepted, "false proof"))
        if ({"interval", "residue"} & accepted) and "combined" not in accepted:
            raise AssertionError((axes, accepted, "combined rule weaker than constituent"))
        counts["layouts"] += 1
        if not injective:
            counts["aliased"] += 1
            continue
        counts["injective"] += 1
        for rule in accepted:
            counts[rule] += 1
        if accepted == {"combined"}:
            key = "needs_mixed_rules_or_joint_bound"
        elif not accepted:
            key = "injective_but_undecided"
        elif "combined" in accepted and "interval" not in accepted:
            key = "residue_helps"
        else:
            continue
        counts[key] += 1
        examples.setdefault(key, {"shape": shape, "strides": strides,
                                 "addresses": sorted(addresses)})
    return {"rank":rank,"max_extent":max_extent,"max_stride":max_stride,
            "counts":dict(sorted(counts.items())),"first_examples":examples}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    result = [audit(3, 4, 10), audit(4, 2, 12)]
    formatted = json.dumps(result, indent=2) + "\n"
    if a.output:
        a.output.write_text(formatted)
    print(formatted, end="")


if __name__ == "__main__":
    main()
