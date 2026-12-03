"""Check tiled rectangular causal masks at both diagonal conventions.

The published FlashAttention 2.1 contract aligns unequal sequence lengths at
their last tokens. This tests that contract, not FlashAttention memory traces.
"""
import argparse
import json
from pathlib import Path

from layoutlab.oracle import enumerate_view,replay_refutation
from layoutlab.verify import verify


def idx(axis): return ["idx",axis]


def allowed(query,key,aligned=True,window=None,strict=False):
    pivot=["+",query,["-","K","Q"]] if aligned else query
    upper=["<" if strict else "<=",key,pivot]
    return upper if window is None else ["and",upper,["<=",["-",pivot,window],key]]


def views(aligned=True,window=None,strict=False):
    root={"shape":["Q","K"],"storage":"scores"}
    tiling=[{"op":"tile","axis":0,"size":8},{"op":"tile","axis":2,"size":16},
            {"op":"permute","order":[0,2,1,3]}]
    before={"op":"mask","predicate":allowed(idx(0),idx(1),window=window)}
    q=["+",["*",8,idx(0)],idx(2)]
    k=["+",["*",16,idx(1)],idx(3)]
    after={"op":"mask","predicate":allowed(q,k,aligned,window,strict)}
    return dict(root,ops=[before,*tiling]),dict(root,ops=[*tiling,after])


def check(left,right):
    return {"check":"equivalent","parameters":{"Q":[1,None],"K":[1,None]},"left":left,"right":right}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--examples",type=Path)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    equal=check(*views(False))
    equal["where"]=[["=","Q","K"]]
    cases={"tiled":check(*views()),"window-seven":check(*views(window=7)),
           "top-left":check(*views(False)), "top-left-square":equal,"strict-diagonal":check(*views(strict=True))}
    result={}
    for tag,spec in cases.items():
        out=verify(spec,3000)
        if out.status=="refuted": assert replay_refutation(spec,out.witness)
        result[tag]=dict(status=out.status,reason=out.reason,witness=out.witness)
        if a.examples and tag in ("tiled","top-left"): (a.examples/f"causal-{tag}.json").write_text(json.dumps(spec,indent=2)+"\n")
    golden={}
    for q,k,expected in [(2,5,[4,5]),(5,2,[0,0,0,1,2])]:
        v={"shape":[q,k],"ops":[{"op":"mask","predicate":allowed(idx(0),idx(1))}]}
        table=enumerate_view(v,{"Q":q,"K":k})
        lens=[sum((i,j) in table.cells for j in range(k)) for i in range(q)]
        assert lens==expected
        assert all(((i,j) in table.cells)==(j<expected[i]) for i in range(q) for j in range(k))
        golden[f"{q}x{k}"]=lens
    data={"cases":result,"published_example_live_prefix_lengths":golden,
          "reference":"https://github.com/Dao-AILab/flash-attention#21-change-behavior-of-causal-flag"}
    if a.output: a.output.write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(data,indent=2))


if __name__=="__main__":
    main()
