"""Compare point SMT, page intervals and literal scalar ownership on small layouts."""
import argparse
from collections import Counter
import json
import random
from layoutlab.oracle import replay_refutation
from layoutlab.paged_intervals import inspect
from layoutlab.paged_oracle import reference
from layoutlab.verify import verify
from research.paged_cases import cases


def fixture(rng,i):
    size,frames=rng.randint(1,5),rng.randint(1,6)
    pool=dict(frames=frames,page_size=size,heads=rng.randint(1,3),dim=rng.randint(1,4),
              layout=rng.choice(("NHD","HND")),storage=rng.choice(("combined","separate")))
    rows=[]
    for _ in range(rng.randint(0,4)):
        length=rng.randrange(3*size+1)
        first=rng.randrange(size)
        count=(first+length+size-1)//size if length else 0
        pages=[rng.randrange(frames) for _ in range(count)]
        if pages and i%13==0: pages.pop()
        if pages and i%17==0: pages[rng.randrange(len(pages))]=rng.choice((-1,frames))
        if i%4==0: pages.append(-1)
        rows.append(dict(length=length,first=first,append=rng.randint(0,length),pages=pages))
    spec=dict(check="paged_append",pool=pool,requests=rows)
    if i%3==0:
        spec["parameters"]={"X":[-1,frames]}
        for row in rows:
            if row["pages"]: row["pages"][rng.randrange(len(row["pages"]))]="X"
    return spec


def audit(seed,count):
    rng=random.Random(seed)
    statuses=Counter()
    concrete_count=replayed=interval_smt_witnesses=0
    for i in range(count):
        s=fixture(rng,i)
        instances=([{"X":j} for j in range(-1,s["pool"]["frames"]+1)] if "parameters" in s else [{}])
        universal=True
        for params in instances:
            literal=reference(s,params)
            interval=inspect(s,params)
            if (interval["status"]=="proved")!=literal: raise AssertionError((s,params,interval))
            if not literal:
                assert replay_refutation(s,interval["witness"])
                replayed+=1
            universal &= literal
            concrete_count+=1
        symbolic=verify(s,1500)
        if symbolic.status!=("proved" if universal else "refuted"): raise AssertionError((s,symbolic.reason))
        if not universal:
            assert replay_refutation(s,symbolic.witness)
        alternative=verify(dict(s,encoding="interval"),1500)
        if alternative.status!=symbolic.status: raise AssertionError((s,alternative.reason))
        if alternative.status=="refuted":
            assert replay_refutation(s,alternative.witness)
            interval_smt_witnesses+=1
        statuses[symbolic.reason]+=1
    # Large page sizes must never force concrete token enumeration in the interval checker.
    large=cases()["unused-suffix"]
    p=10**30
    large["pool"]["page_size"]=p
    large["requests"]=[dict(length=p,append=1,pages=[4]),dict(length=p-1,append=0,pages=[4])]
    safe=inspect(large,{})
    assert safe["status"]=="proved"
    large["requests"][1]["length"]=p
    overlap=inspect(large,{})
    assert replay_refutation(large,overlap["witness"])
    return dict(seed=seed,specifications=count,parameter_instances=concrete_count,interval_witnesses_replayed=replayed,
                interval_smt_witnesses=interval_smt_witnesses,smt_outcomes=dict(statuses),large_page_size=p,large_safe_segments=safe["live_page_segments"],
                large_overlap=overlap["witness"])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=53481);p.add_argument("--count",type=int,default=700)
    a=p.parse_args();print(json.dumps(audit(a.seed,a.count),indent=2))
