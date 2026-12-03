"""Test one-face polynomial certificates on fresh, unbounded periodic guard families."""
import argparse
from collections import Counter
from math import gcd
import json
from pathlib import Path
import random

from layoutlab.oracle import enumerate_view, replay_refutation
from layoutlab.polyhedral import Relations, bounds_obligations, verify_polyhedral, view
from layoutlab.poly_positive import positive_certificate, split_certificate
from layoutlab.verify import verify


def problem(rng):
    m = rng.randint(2, 9)
    units = [a for a in range(1, m) if gcd(a, m) == 1]
    a, c = rng.choices(units, k=2)
    b, d = rng.randrange(m), rng.randrange(m)
    factor, bias, s = rng.randrange(1,4), rng.randrange(4), rng.randrange(1,9)
    pitch = ["+", ["*",factor,"W"], bias]
    def low(x, multiplier, shift):
        return ["mod", ["+",["*",multiplier,["idx",x]],shift],m]
    # The smallest height and width contain a full period in each direction.
    # For positive strides, reducing either coordinate by m only lowers the address.
    # Pitch is nondecreasing in W, so a global minimum occurs at W=m.
    minimum, row, col = min(((factor*m+bias)*x + s*y, x, y)
                           for x in range(m) for y in range(m) if (a*x+b)%m <= (c*y+d)%m)
    return {"check":"in_bounds","parameters":{"N":[m,None],"W":[m,None]},
            "capacity":["+",["*",pitch,"N"],["*",s,"W"]],
            "layout":{"shape":["N","W"],"strides":[pitch,s],"offset":-minimum,
                      "ops":[{"op":"mask","predicate":["<=",low(0,a,b),low(1,c,d)]}]}}, (row,col)


def audit(seed,count):
    rng=random.Random(seed)
    stats=Counter()
    examples={}
    for i in range(count):
        spec, coord=problem(rng)
        start=spec["parameters"]["N"][0]
        for h,w in [(start,start),(start+1,start+2),(2*start,start+1)]:
            obs=enumerate_view(spec["layout"],{"N":h,"W":w})
            if min(addr for _,addr in obs.cells.values()) < 0:
                raise AssertionError("Hand-derived global lower bound violated")
            stats["reference_live_reads"]+=len(obs.cells)
        rel=Relations(spec,2_000_000)
        _,domain,target=bounds_obligations(rel,spec,view(rel,spec["layout"]))[1]
        parts=[p.lift().flatten() for p in domain.get_basic_sets() if not p.is_empty()]
        direct=all(positive_certificate(p,target) is not None for p in parts)
        after=direct or all(positive_certificate(p,target) is not None or split_certificate(p,target) is not None for p in parts)
        stats["direct" if direct else "face_split" if after else "open"]+=1
        label="direct" if direct else "face_split" if after else "open"
        examples.setdefault(label, {"index":i,"spec":spec,"minimizer":[*coord]})
        result=verify_polyhedral(spec)
        if result["status"] not in ("proved","unknown"):
            raise AssertionError((i,spec,result))
        if after and result["status"]!="proved":
            raise AssertionError("Upper bound unexpectedly open")
        stats["forward_"+result["status"]]+=1
        reverse=verify(spec,500)
        if reverse.status not in ("proved","unknown"):
            raise AssertionError((i,spec,reverse.status))
        stats["reverse_"+reverse.status]+=1
        broken=dict(spec,layout=dict(spec["layout"],offset=spec["layout"]["offset"]-1))
        witness={"parameters":{"N":start,"W":start},"first":{"index":list(coord),"read":{"storage":"tensor","element":-1}},
                 "capacity":(spec["layout"]["strides"][0][1][1]*start+spec["layout"]["strides"][0][2])*start+
                 spec["layout"]["strides"][1]*start}
        if not replay_refutation(broken,witness):
            raise AssertionError("Derived failing coordinate disagrees with the concrete reader")
        neg=verify_polyhedral(broken)
        if neg["status"]!="refuted" or not replay_refutation(broken,neg["witness"]):
            raise AssertionError((i,neg))
        stats["short_by_one_refuted"]+=1
    return {"seed":seed,"unbounded_families":count,"counts":dict(stats),"first_examples":examples}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--count",type=int,default=160)
    p.add_argument("--seed",type=int,default=566093)
    p.add_argument("--output",type=Path)
    a=p.parse_args();r=audit(a.seed,a.count)
    if a.output:a.output.write_text(json.dumps(r,indent=2)+"\n")
    print(r["counts"])
