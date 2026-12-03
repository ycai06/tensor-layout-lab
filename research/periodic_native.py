"""Compare checked residue bounds to independently built NumPy masked strided arrays."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
import sys


def fixtures(seed, count):
    rng = random.Random(seed)
    for i in range(count):
        yield {
            "H": rng.randint(1, 19), "W": rng.randint(1, 23),
            "S": rng.randint(-11, 11), "T": rng.randint(-11, 11), "O": rng.randint(-7, 7),
            "p": rng.randint(2, 6), "q": rng.randint(2, 6), "phase": rng.randint(-6, 6),
            "flip": i % 2 == 0, "flip_back": i % 3 == 0,
            "inclusive": i % 5 != 0, "shorten": i % 4 == 0,
        }


def proposed_periods(c):
    periods = [c["p"], c["q"]]
    if c["flip"] != c["flip_back"]:
        periods.reverse()
    if c["shorten"]:
        periods[0] = 1
    return periods


def view(c):
    idx = [["idx", 0], ["idx", 1]]
    pred = ["<=" if c["inclusive"] else "<",
            ["mod", ["+", idx[0], "O"], c["p"]],
            ["mod", ["-", idx[1], "O"], c["q"]]]
    ops = [{"op": "mask", "predicate": pred}]
    if c["flip"]:
        ops.append({"op": "permute", "order": [1, 0]})
    first, second = (c["q"], c["p"]) if c["flip"] else (c["p"], c["q"])
    ops.append({"op": "mask", "predicate": ["<",
                ["mod", ["+", idx[0], c["phase"]], first],
                ["+", 1, ["mod", idx[1], second]]]})
    if c["flip_back"]:
        ops.append({"op": "permute", "order": [1, 0]})
    return {"shape": ["H", "W"], "strides": [["-", "S", "O"], ["+", "T", "O"]],
            "offset": ["*", "O", 2], "ops": ops}


def numpy_reference(cases):
    import numpy as np
    # Each word contains its signed address relative to the center of the allocation.
    words = np.arange(-2048, 2049, dtype=np.int64)
    item = words.itemsize
    result = []
    for c in cases:
        shape = (c["H"], c["W"])
        a = np.ndarray(shape, words.dtype, buffer=words, offset=(2048 + 2*c["O"])*item,
                       strides=((c["S"]-c["O"])*item, (c["T"]+c["O"])*item))
        r, s = np.indices(shape)
        left = (r+c["O"]) % c["p"]
        right = (s-c["O"]) % c["q"]
        live = left <= right if c["inclusive"] else left < right
        m = np.ma.array(a, mask=~live, copy=False)
        if c["flip"]:
            m = m.T
        u, v = np.indices(m.shape)
        p, q = (c["q"], c["p"]) if c["flip"] else (c["p"], c["q"])
        m = np.ma.masked_where((u+c["phase"]) % p > v % q, m, copy=False)
        if c["flip_back"]:
            m = m.T
        table = np.array(m.data, dtype=object)
        table[np.ma.getmaskarray(m)] = None
        result.append(table.tolist())
    return {"numpy": np.__version__, "tables": result}


def compare(cases, native):
    from layoutlab.periodic_extrema import extrema
    stats = Counter()
    for case_number, (c, table) in enumerate(zip(cases, native["tables"], strict=True)):
        params = {k: c[k] for k in ("H", "W", "S", "T", "O")}
        periods = proposed_periods(c)
        decision, _ = extrema(view(c), params, periods)
        rows, cols = len(table), len(table[0])
        def read(index):
            x, y = index
            if not (0 <= x < rows and 0 <= y < cols):
                raise AssertionError((case_number, "coordinate outside NumPy array", index))
            return table[x][y]
        witnesses = {(x, y) for x in range(rows) for y in range(cols)
                     if (table[x][y] is None) != (table[x % periods[0]][y % periods[1]] is None)}
        values = [a for row in table for a in row if a is not None]
        stats["arrays"] += 1
        stats["logical_cells"] += rows*cols
        stats["occupied_cells"] += len(values)
        stats["signed_addresses_below_zero"] += sum(a < 0 for a in values)
        stats["arrays_with_aliasing"] += len(set(values)) < len(values)
        stats["arrays_with_no_live_cells"] += not values
        if witnesses:
            index = decision.get("index", [])
            if decision["status"] != "period_mismatch" or tuple(index) not in witnesses:
                raise AssertionError((case_number, decision))
            expected = [v % p for v, p in zip(index, periods, strict=True)]
            if decision["representative"] != expected:
                raise AssertionError((case_number, "wrong mask representative", decision))
            stats["period_mismatch"] += 1
            continue
        if (decision["status"], decision["shape"], decision["live_cells"]) != ("exact", [rows, cols], len(values)):
            raise AssertionError((case_number, decision))
        for key, fn in (("minimum", min), ("maximum", max)):
            witness = decision[key]
            if not values:
                if witness is not None:
                    raise AssertionError((case_number, "unexpected extremum", key))
            elif fn(values) != witness["address"] or read(witness["index"]) != witness["address"]:
                raise AssertionError((case_number, key, decision))
        stats["exact"] += 1
    return dict(stats)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int, default=735821)
    p.add_argument("--count", type=int, default=1000)
    p.add_argument("--numpy-python", default=sys.executable)
    p.add_argument("--reference", action="store_true", help=argparse.SUPPRESS)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.reference:
        print(json.dumps(numpy_reference(json.load(sys.stdin))))
    else:
        if args.count < 1:
            p.error("count must be positive")
        cases = list(fixtures(args.seed, args.count))
        data = json.dumps(cases, sort_keys=True)
        refs = subprocess.run([args.numpy_python, "-m", "research.periodic_native", "--reference"],
                              input=data, capture_output=True, text=True)
        if refs.returncode:
            sys.exit(refs.stderr)
        native = json.loads(refs.stdout)
        result = {"seed": args.seed, "fixtures_sha256": sha256(data.encode()).hexdigest(),
                  "numpy": native["numpy"], "counts": compare(cases, native)}
        if args.output:
            with args.output.open("x") as f:
                f.write(json.dumps(result, indent=2)+"\n")
        print(json.dumps(result, indent=2))
