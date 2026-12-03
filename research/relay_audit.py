"""Finite reachability with dynamic inventories; no SAT or schedule extraction."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random

from layoutlab.shuffle import Warp,optimize,replay_schedule
from research.warp_cases import warp_cases


def minimum(w):
    universe=sorted(set().union(*w.source,*w.destination))
    bit={v:1<<i for i,v in enumerate(universe)}
    width=len(universe)
    def pack(rows): return sum(sum(bit[v] for v in set(row))<<(width*d) for d,row in enumerate(rows))
    initial=pack(w.source)
    goal=pack(w.destination)
    all_sources=set().union(*w.source)
    if any(v not in all_sources for row in w.destination for v in row): return None
    if initial&goal==goal: return 0
    states={initial}
    wordmask=(1<<width)-1
    for k in range(1,len(universe)*w.lanes+1):
        layer=set()
        for state in states:
            inventories=[(state>>(d*width))&wordmask for d in range(w.lanes)]
            send=[tuple(b for b in bit.values() if b&held) or (0,) for held in inventories]
            offered=set()
            for choices in product(*send):
                present=0
                for value in choices: present|=value
                offered.add(present)
            for supply in offered:
                if any(supply!=other and (supply&other)==supply for other in offered): continue
                options=[tuple((b<<(d*width)) for b in bit.values() if (b&supply) and not(b&held))
                         or (0,) for d,held in enumerate(inventories)]
                for received in product(*options):
                    new=state|sum(received)
                    if new&goal==goal: return k
                    if new!=state: layer.add(new)
        kept=[]
        for state in sorted(layer,key=int.bit_count,reverse=True):
            if not any(state&other==state for other in kept): kept.append(state)
        states=kept
    raise AssertionError("Reachable goal was never filled")


def run(seed,count):
    rng=random.Random(seed)
    cases=[warp_cases()["receiver-contention"]]
    for _ in range(count):
        lanes=rng.randrange(2,4)
        n=rng.randint(1,4)
        src=[tuple(rng.sample(range(n),rng.randint(0,min(n,2)))) for _ in range(lanes)]
        dst=[tuple(rng.sample(range(n),rng.randint(0,min(n,2)))) for _ in range(lanes)]
        cases.append(Warp(src,dst))
    tally=Counter()
    for w in cases:
        actual=minimum(w)
        out=optimize(w,relay=True)
        if actual is None:
            assert out["status"]=="impossible"
            tally["impossible"]+=1
        else:
            direct=optimize(w)
            assert out["status"]=="optimal" and out["upper"]==actual
            assert replay_schedule(w,out["schedule"],relay=True) and out["upper"]<=direct["upper"]
            tally["optimal"]+=1
            if actual<direct["upper"]: tally["strict_relay_gain"]+=1
    return {"seed":seed,"cases":len(cases),"counts":dict(tally)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=9601)
    p.add_argument("--count",type=int,default=450)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    text=json.dumps(run(a.seed,a.count),indent=2)+"\n"
    if a.output: a.output.write_text(text)
    print(text,end="")
