"""Independent finite-state search for minimum direct multicast shuffle rounds."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random

from layoutlab.shuffle import Warp,optimize,replay_schedule,bound_value


def exhaustive(warp):
    # Each bit represents one unfilled (receiving lane, value) requirement.
    # Enumerate complete sets of simultaneous offers. Ignore the identity of
    # equivalent senders after ensuring the offered set is physically possible.
    needs=[(d,v) for d,(have,want) in enumerate(zip(warp.source,warp.destination))
           for v in sorted(set(want)-set(have))]
    if not needs: return 0
    wanted={v for _,v in needs}
    choices=[sorted(set(row)&wanted) or [None] for row in warp.source]
    possible={frozenset(v for v in offering if v is not None) for offering in product(*choices)}
    maximal=[offer for offer in possible if not any(offer<other for other in possible)]
    if not wanted<=set().union(*maximal): return None
    full=(1<<len(needs))-1
    by_lane=[[i for i,(lane,_) in enumerate(needs) if lane==d] for d in range(warp.lanes)]
    states={0}
    for depth in range(1,len(needs)+1):
        layer=set()
        for state in states:
            for offered in maximal:
                options=[[1<<i for i in ids if not state&(1<<i) and needs[i][1] in offered] or [0]
                         for ids in by_lane]
                for received in product(*options):
                    after=state|sum(received)
                    if after==full: return depth
                    if after!=state: layer.add(after)
        # A superset of completed reads can follow any continuation of a
        # subset because retained values never consume future send capacity.
        kept=[]
        for state in sorted(layer,key=int.bit_count,reverse=True):
            if not any(state&old==state for old in kept): kept.append(state)
        states=kept
    raise AssertionError("All demanded values available but no schedule")


def run(seed,count):
    rng=random.Random(seed)
    tally=Counter(); examples={}
    for _ in range(count):
        n=rng.randint(2,4); alphabet=rng.randint(2,6)
        src=[tuple(sorted(rng.sample(range(alphabet),rng.randint(1,min(alphabet,3))))) for _ in range(n)]
        dst=[tuple(sorted(rng.sample(range(alphabet),rng.randint(1,min(alphabet,3))))) for _ in range(n)]
        w=Warp(tuple(src),tuple(dst))
        exact=exhaustive(w)
        result=optimize(w)
        if exact is None:
            assert result["status"]=="impossible"
            tally["impossible"]+=1
            continue
        assert result["status"]=="optimal" and result["lower"]==result["upper"]==exact
        assert replay_schedule(w,result["schedule"])
        tally["optimal"]+=1
        bound=bound_value(w,result["initial_bound"])
        for label,test in (("greedy_suboptimal",result["greedy_rounds"]>exact),
                           ("simple_bound_loose",bound<exact)):
            if test:
                tally[label]+=1
                examples.setdefault(label,dict(source=src,destination=dst,optimum=exact,
                                               greedy=result["greedy_rounds"],simple_bound=bound))
    return {"seed":seed,"problems":count,"counts":dict(tally),"examples":examples}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--count",type=int,default=1200)
    p.add_argument("--seed",type=int,default=7024)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=json.dumps(run(a.seed,a.count),indent=2)+"\n"
    if a.output: a.output.write_text(result)
    print(result,end="")
