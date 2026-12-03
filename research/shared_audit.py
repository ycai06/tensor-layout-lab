"""Compare graph reachability against independently stepped threads and copy engines."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random

from layoutlab.shared import verify_shared,replay
from layoutlab.shared_oracle import enumerate_program
from research.shared_schedules import Tile,pipeline


def exchange():
    return {"capacity_words":2,"threads":[
            [["async",0,[7]],["commit"],["wait",0],["barrier","ready"],["read",1,[9]]],
            [["async",1,[9]],["commit"],["wait",0],["barrier","ready"],["read",0,[7]]]],
            "barriers":{"ready":[0,1]}}


def family(rng):
    n=rng.choice([2,2,3])
    progs=[[] for _ in range(n)]
    barriers={}
    for phase in range(rng.randint(1,2)):
        asyncs=[]
        for tid,ops in enumerate(progs):
            a=rng.randrange(2)
            w=rng.choice([1,2])
            if rng.randrange(4)==0:
                ops.append(["read",a,[w]])
            elif rng.randrange(2):
                ops.extend([["async",a,[w]],["commit"]])
                asyncs.append(tid)
            else:
                ops.append(["write",a,[w]])
        for tid in asyncs:
            progs[tid].append(["wait",rng.randrange(2)])
        if rng.randrange(3):
            label=str(phase)
            members=[t for t in range(n) if rng.randrange(4)] or [0]
            barriers[label]=members
            for t in members: progs[t].append(["barrier",label])
    for ops in progs: ops.append(["wait",0])
    return {"capacity_words":2,"threads":progs,"barriers":barriers,"initial":{"0":1,"1":2}}


def campaign(seed,count):
    rng=random.Random(seed)
    results=Counter()
    states=0
    for i in range(count):
        s=family(rng)
        a=verify_shared(s)
        b=enumerate_program(s)
        if a["status"]!=b["status"] or not replay(s,a):
            raise AssertionError((i,s,a,b))
        results[a["status"]]+=1
        states+=b["reachable_states"]
    exhaustive=Counter()
    # Vary commit grouping, wait depth, barriers, and whether threads share destinations.
    for merge,wait,barrier,same,late,wrong in product(range(2),range(3),range(2),range(2),range(2),range(2)):
        p=exchange()
        for t,ops in enumerate(p["threads"]):
            ops.clear()
            ops.append(["async",0 if same else t,[3+t]])
            if not merge: ops.append(["commit"])
            ops.extend([["async",2+t,[9+t]],["commit"],["wait",wait]])
            if barrier: ops.append(["barrier","ready"])
            if late: ops.append(["wait",0])
            ops.extend([["read",0 if same else 1-t,[3+(t if wrong else 1-t)]],["wait",0]])
        p["capacity_words"]=4
        if not barrier: p["barriers"]={}
        a=verify_shared(p)
        b=enumerate_program(p)
        if a["status"]!=b["status"] or not replay(p,a): raise AssertionError(p)
        exhaustive[a["status"]]+=1
        states+=b["reachable_states"]
    pipelines=Counter()
    read_words=0
    for shape,steps,stages,mode,vec in product([(2,4),(4,4),(4,8),(8,8)],
                                               [1,2,5,9],[2,3],["split","deferred","synchronous"],[1,4]):
        h,w=shape
        for control in ("original","warp","missing_ready","stale","no_release"):
            cfg={"scope":"warp"} if control=="warp" else {}
            if control=="missing_ready": cfg["ready"]=False
            if control=="stale": cfg["stale_slot"]=True
            if control=="no_release": cfg["release"]=False
            s=pipeline(Tile(h,w,vec,1,min(2,w.bit_length()-1)),steps,stages,mode,
                       valid_words=max(0,steps*h*w*vec-3),**cfg)
            a=verify_shared(s)
            if control=="original" and a["status"]!="proved": raise AssertionError((control,a))
            if not replay(s,a): raise AssertionError((control,a))
            pipelines[control+"."+a["status"]]+=1
            read_words+=a.get("read_words",0)
    dead={"capacity_words":1,"threads":[[["barrier","a"],["barrier","b"]],
             [["barrier","b"],["barrier","a"]]],"barriers":{"a":[0,1],"b":[0,1]}}
    a=verify_shared(dead)
    assert a["status"]==enumerate_program(dead)["status"]=="deadlock" and replay(dead,a)
    return dict(seed=seed,random=dict(results),group_grid=dict(exhaustive),states_visited=states,
                pipelines=dict(pipelines),verified_pipeline_read_words=read_words,barrier_cycle="replayed")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=89021)
    p.add_argument("--count",type=int,default=400)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    s=json.dumps(campaign(a.seed,a.count),indent=2)+"\n"
    if a.output: a.output.write_text(s)
    print(s,end="")
