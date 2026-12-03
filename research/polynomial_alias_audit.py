"""Compare symbolic root separation against exhaustive finite parameter/coordinate pairs."""
import argparse
from collections import Counter
import json
import random
from layoutlab.oracle import enumerate_view,replay_refutation
from layoutlab.polyhedral import verify_polyhedral
from research.polynomial_bounds_audit import example


def audit(seed,count):
    rng = random.Random(seed)
    decision = Counter()
    methods = Counter()
    instances=cells=replayed=0
    for i in range(count):
        s = example(rng)
        del s["capacity"]
        s["check"] = "injective"
        v=s["layout"]
        if i%3==0:
            pitch=rng.choice([["-","W",1],["*","R","W"],["-","W","R"],["+",["*","R","R"],1]])
            v["strides"][0]=pitch
            v["strides"][1]=rng.choice((1,-1,2,4))
        if i%7==0:
            # Force multiple output owners for individual live roots.
            v["shape"].append(1)
            v["strides"].append(0)
            v["ops"].insert(0,dict(op="broadcast",axis=2,size=2))
        if i%4==0:
            # Exchange root axes (including physical stride order) before
            # applying the original transformation chain.
            v["shape"][0],v["shape"][1]=v["shape"][1],v["shape"][0]
            v["strides"][0],v["strides"][1]=v["strides"][1],v["strides"][0]
            order=[1,0,*range(2,len(v["shape"]))]
            v["ops"].insert(0,dict(op="permute",order=order))
        alias=False
        for r in range(1,s["parameters"]["R"][1]+1):
            for w in range(1,s["parameters"]["W"][1]+1):
                table=enumerate_view(v,dict(R=r,W=w))
                alias |= len(set(table.cells.values()))!=len(table.cells)
                instances+=1
                cells+=len(table.cells)
        expected = "refuted" if alias else "proved"
        ans=verify_polyhedral(s)
        if ans["status"] not in (expected,"unknown"): raise AssertionError((s,expected,ans))
        if ans["status"]=="refuted":
            if not replay_refutation(s,ans["witness"]): raise AssertionError(ans)
            replayed+=1
        methods.update(ans.get("pieces",{}))
        decision[expected,ans["status"]] += 1
    return dict(specifications=count,seed=seed,parameter_instances=instances,concrete_live_reads=cells,
                replayed=replayed,separation_methods=dict(methods),
                decisions=[dict(oracle=k[0],checker=k[1],count=n) for k,n in sorted(decision.items())])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=41942)
    p.add_argument("--count",type=int,default=250)
    a=p.parse_args()
    print(json.dumps(audit(a.seed,a.count),indent=2))
