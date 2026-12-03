"""Differential audit of placement optima and transition provenance under plan mutations."""
import argparse
from collections import Counter
from copy import deepcopy
import json
import random
from layoutlab.paged_repair import optimize
from layoutlab.paged_transition import verify_transition
from layoutlab.paged_transition_oracle import exhaustive_cost,reference_transition


def problem(rng):
    size=rng.randint(2,5)
    old=rng.randint(1,3)
    leases=rng.randint(0,2)
    requests=[]
    # Keep unrestricted exhaustive placement enumeration tractable.
    remaining=rng.randint(1,6)
    while remaining:
        pages=rng.randint(1,min(remaining,2))
        first=rng.randrange(size)
        last=rng.randint(first+1 if pages==1 else 1,size)
        length=(pages-1)*size+last-first
        requests.append(dict(first=first,length=length,append=rng.randrange(length+1),
                             pages=[rng.randrange(old) for _ in range(pages)]))
        remaining-=pages
    pool=dict(frames=old+leases,page_size=size,heads=rng.randint(1,2),dim=rng.randint(1,3),
              layout=rng.choice(("NHD","HND")),storage=rng.choice(("separate","combined")))
    return dict(check="paged_append",pool=pool,requests=requests),list(range(old,old+leases))


def mutations(plan,spec,fresh):
    p=deepcopy(plan)
    yield p
    yield dict(p,remap=[])
    yield dict(p,copies=[])
    for j in range(len(p["copies"])):
        yield dict(p,copies=p["copies"][:j]+p["copies"][j+1:])
        yield dict(p,copies=p["copies"]+[p["copies"][j]])
        q=deepcopy(p);q["copies"][j][0]=(q["copies"][j][0]+1)%spec["pool"]["frames"]
        yield q
    if p["remap"]:
        yield dict(p,remap=p["remap"]+[p["remap"][0]])
        q=deepcopy(p);q["remap"][0][2]=spec["pool"]["frames"]
        yield q
    if fresh:
        yield dict(p,copies=p["copies"]+[[0,fresh[0],0,1]])


def audit(count,seed):
    rng=random.Random(seed)
    tested=Counter();costs=Counter()
    all_assignments=0
    for _ in range(count):
        spec,fresh=problem(rng)
        expected,tried=exhaustive_cost(spec,{},fresh)
        all_assignments+=tried
        got=optimize(spec,{},fresh)
        if expected is None:
            assert got["status"]=="infeasible",got
            tested["infeasible"]+=1
            continue
        if got["status"]!="optimal" or tuple(got["costs"])!=expected: raise AssertionError((spec,fresh,got,expected))
        tested["optimal"]+=1
        costs[str(expected[0])]+=1
        for plan in mutations(got["plan"],spec,fresh):
            exact=reference_transition(spec,{},fresh,plan)
            check=verify_transition(spec,{},fresh,plan)
            if (check["status"]=="proved")!=exact: raise AssertionError((spec,fresh,plan,exact,check))
            tested["valid_transitions" if exact else "invalid_transitions"]+=1
    return dict(seed=seed,problems=count,enumerated_placements=all_assignments,
                decisions=dict(tested),feasible_by_fresh_frames=dict(costs))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--count",type=int,default=350);p.add_argument("--seed",type=int,default=93629)
    a=p.parse_args();print(json.dumps(audit(a.count,a.seed),indent=2))
