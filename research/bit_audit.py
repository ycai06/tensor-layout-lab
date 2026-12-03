"""Compare polynomial certificates with exhaustive domains and direct bank counts."""
import argparse
import json
from pathlib import Path
import random

from layoutlab.bitlinear import BitMap,certificate,verify_certificate,warp_read_degree


def exhaustive(n,m,columns,offset):
    outputs=[]
    for x in range(1<<n):
        # Calculate each output bit by counting its contributing input bits.
        out=0
        for row in range(m):
            total=(offset>>row)&1
            for i in range(n):
                total+=((x>>i)&1)*((columns[i]>>row)&1)
            out+=(total%2)<<row
        outputs.append(out)
    return outputs


def campaign(seed):
    rng=random.Random(seed)
    cases=0
    cells=0
    bank_checks=0
    for n in range(8):
        for m in range(8):
            for _ in range(20):
                t=BitMap(m,tuple(rng.randrange(1<<m) for _ in range(n)),rng.randrange(1<<m))
                cert=certificate(t)
                actual=exhaustive(n,m,t.columns,t.offset)
                assert verify_certificate(t,cert) and len(set(actual))==1<<cert["rank"]
                assert actual==[t.apply(x) for x in range(1<<n)]
                if n==5:
                    buckets={}
                    for y in actual: buckets.setdefault(y%32,set()).add(y)
                    prediction=warp_read_degree(t)
                    assert len(buckets)==prediction["active_banks"]
                    assert {len(v) for v in buckets.values()}=={prediction["distinct_words_per_active_bank"]}
                    bank_checks+=1
                cells+=len(actual); cases+=1
    # A 128-bit domain cannot be checked by enumeration. Independent inverse
    # and spanning equations validate the much larger matrices.
    large=[]
    for n,m in ((64,128),(128,64),(128,128),(191,193)):
        t=BitMap(m,tuple(rng.getrandbits(m) for _ in range(n)),rng.getrandbits(m))
        c=certificate(t)
        assert verify_certificate(t,c)
        large.append(dict(input_bits=n,output_bits=m,rank=c["rank"]))
    return dict(seed=seed,enumerated_cases=cases,enumerated_offsets=cells,warp_histograms=bank_checks,
                large_certificate_checks=large)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--seed",type=int,default=3942)
    a=p.parse_args()
    text=json.dumps(campaign(a.seed),indent=2)+"\n"
    if a.output: a.output.write_text(text)
    print(text,end="")
