"""Compare symbolic forward relations with concrete tables and the reverse SMT verifier."""
import argparse
import copy
from collections import Counter
import json
from pathlib import Path
import random
from time import perf_counter

import islpy
from layoutlab.oracle import check_point, replay_refutation
from layoutlab.polyhedral import verify_polyhedral
from layoutlab.verify import verify
from research.differential import case


def audit(count, seed):
    rng = random.Random(seed)
    totals = Counter()
    replayed = 0
    start = perf_counter()
    for _ in range(count):
        layout = case(rng)
        shifted = copy.deepcopy(layout)
        shifted["offset"] += 1
        for spec in (dict(check="injective",layout=layout),
                     dict(check="in_bounds",layout=layout,capacity=20),
                     dict(check="equivalent",left=layout,right=shifted)):
            answer = verify_polyhedral(spec)
            expected = "proved" if check_point(spec,{}) else "refuted"
            if answer["status"] != expected:
                raise AssertionError((spec, answer, expected))
            totals[(spec["check"],expected)] += 1
            if expected == "refuted":
                if not replay_refutation(spec,answer["witness"]): raise AssertionError(answer)
                replayed += 1
    fixed_seconds = perf_counter()-start
    symbolic = []
    for path in sorted(Path("examples").glob("*.json")):
        spec = json.loads(path.read_text())
        if spec.get("check") not in ("equivalent","injective","in_bounds"): continue
        t = perf_counter()
        answer = verify_polyhedral(spec)
        elapsed = perf_counter()-t
        reverse = verify(spec,500)
        if {answer["status"],reverse.status} == {"proved","refuted"}:
            raise AssertionError((path,answer,reverse.status))
        if answer["status"] == "refuted":
            if not replay_refutation(spec,answer["witness"]): raise AssertionError(answer)
        symbolic.append(dict(example=path.stem, forward=answer, reverse=reverse.status,
                             forward_seconds=elapsed))
    return dict(islpy=islpy.__version__,seed=seed,random_chains=count,
                concrete=[dict(check=k[0],status=k[1],count=n) for k,n in sorted(totals.items())],
                concrete_witnesses_replayed=replayed,concrete_seconds=fixed_seconds,
                reverse_timeout_ms=500, symbolic=symbolic)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count",type=int,default=500)
    parser.add_argument("--seed",type=int,default=120303)
    args = parser.parse_args()
    print(json.dumps(audit(args.count,args.seed),indent=2))
