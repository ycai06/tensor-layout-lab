"""Differential bounds tests for parameterized pitched, flipped and masked views."""
import argparse
from collections import Counter
import json
import random
from layoutlab.oracle import enumerate_view, expr, replay_refutation
from layoutlab.polyhedral import verify_polyhedral


def example(rng):
    scale = rng.randrange(1,5)
    padding = rng.randrange(4)
    base = rng.randrange(3)
    pitch = ["+",["*",scale,"W"],padding]
    row_span = ["*",["-","R",1],pitch]
    col_span = ["*",["-","W",1],scale]
    rs,cs = rng.choice((-1,1)),rng.choice((-1,1))
    offset = ["+",base,["+",row_span if rs<0 else 0,col_span if cs<0 else 0]]
    capacity = ["+",["+",base,["+",row_span,col_span]],rng.choice((-2,0,1,1,1,2,4))]
    layout = {"shape":["R","W"],"strides":[["*",rs,pitch],cs*scale],"offset":offset,"ops":[]}
    if rng.randrange(3)==0:
        layout["ops"].append({"op":"mask","predicate":rng.choice([False,
            ["<",["idx",0],["idx",1]],["=",["mod",["idx",1],2],0]])})
    if rng.randrange(2):
        layout["ops"].append({"op":"tile","axis":rng.randrange(2),"size":rng.randrange(2,5)})
    if rng.randrange(6)==0: layout["offset"]=["-",offset,2]
    return {"check":"in_bounds","parameters":{"R":[1,rng.randint(2,5)],"W":[1,rng.randint(2,6)]},
            "capacity":capacity,"layout":layout}


def audit(seed,count):
    rng = random.Random(seed)
    results = Counter()
    inputs = live_reads = replayed = 0
    for _ in range(count):
        s = example(rng)
        negative = out = False
        for r in range(1,s["parameters"]["R"][1]+1):
            for w in range(1,s["parameters"]["W"][1]+1):
                params=dict(R=r,W=w)
                cap=expr(s["capacity"],params)
                table=enumerate_view(s["layout"],params)
                negative |= cap<0
                out |= any(not 0<=element<cap for _,element in table.cells.values())
                inputs += 1
                live_reads += len(table.cells)
        expected = "invalid" if negative else "refuted" if out else "proved"
        got=verify_polyhedral(s)
        status=got["status"]
        if status not in ("unknown",expected): raise AssertionError((s,expected,got))
        if status=="refuted":
            if not replay_refutation(s,got["witness"]): raise AssertionError(got)
            replayed += 1
        if status=="invalid" and expr(s["capacity"],got["witness"])>=0: raise AssertionError(got)
        results[expected,status] += 1
    return dict(seed=seed,specifications=count,concrete_parameter_instances=inputs,
                concrete_live_reads=live_reads,replayed=replayed,
                decisions=[dict(oracle=a,checker=b,count=n) for (a,b),n in sorted(results.items())])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=43841)
    p.add_argument("--count",type=int,default=250)
    a=p.parse_args()
    print(json.dumps(audit(a.seed,a.count),indent=2))
