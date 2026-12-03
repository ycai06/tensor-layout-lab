"""Packed Q/K/V split and head transpose in the workspace GPT engine.

Before .contiguous(), K addresses the middle of each packed token. Build a
decomposed view and an independently authored closed-form address. The two
descriptions should agree for any positive batch and sequence length.
"""
import json
from pathlib import Path
from layoutlab.verify import verify
from layoutlab.oracle import replay_refutation


def documents():
    B,T,H,D = "B","T",4,32
    model = {"storage":"packed","shape":[B,T,3,H,D],"ops":[
        {"op":"slice","axis":2,"start":1,"step":1,"count":1},
        {"op":"merge","axis":2},
        {"op":"permute","order":[0,2,1,3]}]}
    width=H*D
    derived={"storage":"packed","shape":[B,H,T,D],"offset":width,
             "strides":[["*",T,3*width],D,3*width,1]}
    def eq(left,right):
        return {"check":"equivalent","parameters":{"B":[1,None],"T":[1,None]},"left":left,"right":right}
    wrong=dict(derived,strides=[["*",T,3*width],D,width,1])
    allocation=["*",["*","B","T"],3*width]
    return {"correct":eq(model,derived),"missing-three":eq(model,wrong),
            "within-packed":{"check":"in_bounds","parameters":{"B":[1,None],"T":[1,None]},"layout":model,"capacity":allocation},
            "unique":{"check":"injective","parameters":{"B":[1,None],"T":[1,None]},"layout":model}}


if __name__=="__main__":
    for name,spec in documents().items():
        path=Path(f"examples/qkv-{name}.json")
        path.write_text(json.dumps(spec,indent=2)+"\n")
        r=verify(spec,2000)
        print(name,r.status,r.reason)
        if r.status=="refuted":
            assert replay_refutation(spec,r.witness)
            print(json.dumps(r.witness))
