"""Generate concrete forward-oracle tables and check all entries against Coq's inverse reader."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random

from layoutlab.certificate import kernel_artifact
from layoutlab.guardcert import render
from research.differential import case, compare_cells


def campaign(seed, count, directory, replay=False):
    rng = random.Random(seed)
    counts, operations = Counter(), Counter()
    modules, cases = [], []
    for i in range(count):
        view = case(rng)
        rank = len(view["shape"])
        # Include an index-dependent mask on the root side or the output side.
        if i % 3 != 0:
            axis = rng.randrange(rank) if i % 3 == 1 else 0
            pred = ["=", ["mod", ["+", ["idx", axis], i], 3], rng.randrange(3)]
            mask = {"op":"mask","predicate": pred}
            if i % 3 == 1:
                view["ops"].insert(0, mask)
            else:
                view["ops"].append(mask)
        spec = {"view":view}
        cells, live = compare_cells(view)
        source = render(spec, "view", [{}])
        lines = [line for line in source.splitlines() if not line.startswith(("From ","Open Scope","Print Assumptions","Import ListNotations"))]
        modules.append(f"Module Case{i}.\n" + "\n".join(lines) + f"\nEnd Case{i}.")
        counts.update(cases=1, cells=cells, live=live, masked=cells-live)
        operations.update(op["op"] for op in view["ops"])
        cases.append(spec)
    source = ("From Coq Require Import ZArith Bool Lia Ring List.\nFrom LayoutLab Require Import Guarded.\n"
              "Import ListNotations.\nOpen Scope Z_scope.\n" + "\n".join(modules))
    audit = {"seed":seed,"count":count,"counts":dict(counts),"operations":dict(operations)}
    kernel_artifact({"cases":cases},source,directory,replay,{"audit.json":audit})
    return audit


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("--seed",type=int,default=9071)
    parser.add_argument("--count",type=int,default=24)
    parser.add_argument("--replay",action="store_true")
    args=parser.parse_args()
    print(json.dumps(campaign(args.seed,args.count,args.directory,args.replay)))
