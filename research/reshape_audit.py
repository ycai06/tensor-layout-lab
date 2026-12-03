"""Compare sparse floor coefficients with address enumeration, core SMT and witness replay."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random

from layoutlab.evidence import save
from layoutlab.replay import replay
from layoutlab.reshape import synthesize,replay_reshape
from layoutlab.reshape_oracle import enumerate_reshape
from layoutlab.verify import verify
from research.reshape_cases import generate,symbolic


def study(seed,count):
    rng=random.Random(seed)
    counters=Counter()
    def inspect(s,solver=False):
        result=synthesize(s,{})
        oracle=enumerate_reshape(s,{})
        positive=result["status"]=="proved"
        if positive!=oracle["possible"]: raise AssertionError((s,result,oracle))
        if positive and result["strides"]!=oracle["strides"]: raise AssertionError(s)
        if not positive and not replay_reshape(s,result["witness"]): raise AssertionError(s)
        if solver and verify(s).status!=result["status"]: raise AssertionError(s)
        counters.update(cases=1,possible=int(positive),impossible=int(not positive),cells=oracle.get("cells",0),
                        solver=int(solver))
    for i in range(count):
        inspect(generate(rng),solver=i<200)
    # Exhaust every stride triple in a bounded signed box and reshape across a
    # source boundary, with optional singleton insertion and both axis orders.
    for strides,target,order in product(product(range(-3,4),repeat=3),
            ([12],[2,6],[6,2],[4,3],[3,4],[2,2,3],[1,3,2,2]),["C","F"]):
        inspect({"check":"reshape_view","source":{"shape":[2,3,2],"strides":list(strides)},
                 "target_shape":target,"order":order})
    giant={"check":"reshape_view","source":{"shape":[2,10**30],"strides":[10**30+1,1]},
           "target_shape":[2*10**30]}
    w=synthesize(giant,{})["witness"]
    if w["flat"]!=10**30 or not replay_reshape(giant,w): raise AssertionError(giant)
    return {"seed":seed,"counts":dict(counters),"huge_witness":w}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--evidence",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--cvc5",type=Path)
    p.add_argument("--seed",type=int,default=50471)
    p.add_argument("--count",type=int,default=4000)
    args=p.parse_args()
    result=study(args.seed,args.count)
    if args.evidence:
        cases={}
        for name,s in symbolic().items():
            d=args.evidence/name
            if not args.replay:
                args.evidence.mkdir(parents=True,exist_ok=True)
                save(d,s,verify(s,5000),5000)
            if json.loads((d/"spec.json").read_text())!=s: raise ValueError("Changed reshape evidence input")
            cases[name]=replay(d,5000,args.cvc5)
        result["symbolic"]=cases
    text=json.dumps(result,indent=2)+"\n"
    if args.output: args.output.write_text(text)
    print(json.dumps(result["counts"]))
