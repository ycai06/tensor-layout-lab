"""Compare affine routing certificates to unrestricted per-slot owner search."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random

from layoutlab.bitlinear import BitMap
from layoutlab.routing import Distribution,SCOPES,find_route,verify_route


def minimum_by_enumeration(src,dst):
    owners={}
    for x in range(1<<src.logical.input_bits):
        owners.setdefault(src.logical.apply(x),[]).append(x)
    for level,scope in enumerate(SCOPES,1):
        src_span=1<<sum(src.widths[:level])
        dst_span=1<<sum(dst.widths[:level])
        viable=all(any(x//src_span==y//dst_span for x in owners.get(dst.logical.apply(y),[]))
                   for y in range(1<<dst.logical.input_bits))
        if viable: return scope
    return None


def run(seed,count):
    rng=random.Random(seed)
    outcomes=Counter()
    for _ in range(count):
        output=rng.randrange(1,6)
        hardware=(rng.randrange(3),rng.randrange(3),rng.randrange(2))
        def sample():
            widths=(rng.randrange(3),*hardware)
            cols=tuple(rng.randrange(1<<output) for _ in range(sum(widths)))
            return Distribution((1<<output,),widths,BitMap(output,cols,rng.randrange(1<<output)))
        src,dst=sample(),sample()
        route=find_route(src,dst)
        assert verify_route(src,dst,route)
        actual=minimum_by_enumeration(src,dst)
        assert actual==route["minimum_scope"],(src,dst,route,actual)
        outcomes[actual or "impossible"]+=1
    return {"seed":seed,"pairs":count,"minimum_scope_counts":dict(outcomes)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--seed",type=int,default=6528)
    p.add_argument("--count",type=int,default=3000)
    a=p.parse_args()
    text=json.dumps(run(a.seed,a.count),indent=2)+"\n"
    if a.output: a.output.write_text(text)
    print(text,end="")
