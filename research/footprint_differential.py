"""Check symbolic byte footprints against literal sets of addressed bytes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random

from layoutlab.oracle import check_point,enumerate_view,replay_refutation
from layoutlab.verify import verify
from research.differential import case


def campaign(seed,count):
    rng=random.Random(seed)
    results=Counter()
    checks=0
    for _ in range(count):
        def descriptor():
            view=case(rng)
            view["storage"]=rng.choice(["workspace","workspace","other"])
            return {"view":view,"element_bytes":rng.choice([1,2,4,8]),
                    "access_bytes":rng.randint(1,17),"origin_bytes":rng.randint(-12,12)}
        left,right=descriptor(),descriptor()
        if rng.randrange(3)==0:
            right=dict(left,origin_bytes=left["origin_bytes"]+rng.randint(0,16))
        def byte_sets(d):
            t=enumerate_view(d["view"],{})
            groups=[]
            for storage,element in t.cells.values():
                lo=element*d["element_bytes"]+d["origin_bytes"]
                groups.append({(storage,b) for b in range(lo,lo+d["access_bytes"])})
            return groups
        a,b=byte_sets(left),byte_sets(right)
        lhs=set().union(*a)
        rhs=set().union(*b)
        cap,align=rng.randrange(300),rng.choice((1,2,4,8,16,32))
        residue=rng.randrange(align)
        for spec,truth in [
                ({"check":"byte_unique","access":left},len(lhs)==sum(map(len,a))),
                ({"check":"byte_disjoint","left":left,"right":right},not lhs&rhs),
                ({"check":"byte_bounds","access":left,"capacity_bytes":cap},all(0<=i<cap for _,i in lhs)),
                ({"check":"byte_aligned","access":left,"alignment":align,"base_residue":residue},
                 all((min(i for _,i in g)+residue)%align==0 for g in a))]:
            result=verify(spec)
            assert check_point(spec,{})==truth and result.status==("proved" if truth else "refuted"),(spec,truth,result.reason)
            if not truth: assert replay_refutation(spec,result.witness)
            results[spec["check"]+"."+result.status]+=1
            checks+=1
    return {"seed":seed,"pairs":count,"property_checks":checks,"outcomes":dict(sorted(results.items()))}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--count",type=int,default=350)
    p.add_argument("--seed",type=int,default=7629)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    data=json.dumps(campaign(args.seed,args.count),indent=2)+"\n"
    if args.output: args.output.write_text(data)
    print(data,end="")
