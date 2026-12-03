"""Compare periodic collision witnesses to enumeration, SMT and large boundary examples."""
import argparse
from collections import Counter
from itertools import product
import json
from math import lcm
from pathlib import Path
import random

from layoutlab.oracle import replay_refutation
from layoutlab.verify import verify
from research.periodic_alias import decide, first_multiplier


def grid(shape):
    return product(*(range(n) for n in shape))


def finite(shape, strides, periods, residues, offset):
    out = {}
    for i,j in grid(shape):
        if (i % periods[0], j % periods[1]) in residues:
            out[i,j] = offset + i*strides[0] + j*strides[1]
    return out


def solver_case(shape, strides, periods, live, offset):
    rule=False
    for rep in sorted(live):
        match = [["=", ["mod", ["idx", i], periods[i]], rep[i]] for i in range(2)]
        rule = ["or", rule, ["and", *match]]
    return {"check":"injective", "layout":{"shape":list(shape), "strides":list(strides),
            "offset":offset, "ops":[{"op":"mask","predicate":rule}]}}


def compare(shape, strides, periods, live, stats, crosscheck=False):
    offset=-11
    table=finite(shape,strides,periods,live,offset)
    collision=len(table)!=len(set(table.values()))
    result=decide(shape,strides,periods,live,offset)
    if (result["status"]=="alias")!=collision or result["status"]=="unknown":
        raise AssertionError((shape,strides,periods,live,result))
    if collision:
        a,b=tuple(result["first"]),tuple(result["second"])
        if a==b or a not in table or b not in table or table[a]!=table[b] or result["address"]!=table[a]:
            raise AssertionError(("bad witness",result))
    stats["finite_cases"]+=1
    stats["logical_cells"]+=shape[0]*shape[1]
    stats["alias" if collision else "injective"]+=1
    if crosscheck:
        spec=solver_case(shape,strides,periods,live,offset)
        direct=verify(spec,1000)
        if direct.status!=("refuted" if collision else "proved"):
            raise AssertionError(("SMT disagreement",spec,result,direct.status))
        if collision and not replay_refutation(spec,direct.witness):
            raise AssertionError(("bad general verifier witness",spec,direct.witness))
        stats["independent_smt_cases"]+=1


def audit(seed):
    stats=Counter()
    for shape in product(range(1,6),repeat=2):
        for strides in product(range(-2,3),repeat=2):
            for bitmap in range(16):
                live={cell for i,cell in enumerate(grid((2,2))) if bitmap >> i & 1}
                compare(shape,strides,(2,2),live,stats)
    rng=random.Random(seed)
    for n in range(1200):
        shape=tuple(rng.randint(1,15) for _ in range(2))
        strides=tuple(rng.randrange(-15,16) for _ in range(2))
        periods=tuple(rng.randint(1,6) for _ in range(2))
        live={cell for cell in grid(periods) if rng.randrange(4)==0}
        compare(shape,strides,periods,live,stats,crosscheck=n<100)
    # Check modular reduction apart from the alias tests, including unreachable classes.
    for _ in range(5000):
        periods=tuple(rng.randint(1,16) for _ in range(2))
        start=tuple(rng.randrange(p) for p in periods)
        end=tuple(rng.randrange(p) for p in periods)
        direction=tuple(rng.randint(-10,10) for _ in periods)
        expected=next((k for k in range(1,lcm(*periods)+1)
                       if all((a+k*d)%p==b for a,b,d,p in zip(start,end,direction,periods,strict=True))),None)
        if first_multiplier(direction,start,end,periods)!=expected:
            raise AssertionError((periods,start,end,direction,expected))
        stats["independent_multiplier_cases"]+=1
    period=10**30+1
    args={"strides":[1,-1],"periods":[period,period+1],"residues":[[0,0]]}
    cycle=period*(period+1)
    huge={}
    for name,shape,status in [("tight",[cycle+1,cycle+1],"alias"),("one_row_short",[cycle,cycle+1],"injective")]:
        result=decide(shape,**args)
        if result["status"]!=status or result["pairs_examined"]!=1:
            raise AssertionError((name,result))
        if status=="alias" and {tuple(result["first"]),tuple(result["second"])}!={(0,0),(cycle,cycle)}:
            raise AssertionError(result)
        huge[name]={"spec":{"shape":shape,**args},"result":result}
    capped=decide([2,2],[2,1],[2,2],list(grid((2,2))),pair_limit=1)
    if capped["status"]!="unknown":raise AssertionError(capped)
    return {"seed":seed,"counts":dict(stats),"huge":huge,"pair_limit_negative_control":capped}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=917341)
    p.add_argument("--output",type=Path)
    args=p.parse_args();result=audit(args.seed)
    if args.output:
        with args.output.open("x") as f:f.write(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result["counts"],indent=2))
