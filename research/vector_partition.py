"""Scalar prefix, vector body and scalar tail for contiguous, unpadded rows."""
import argparse
import json
from pathlib import Path

from layoutlab.oracle import replay_refutation
from layoutlab.verify import verify


def models():
    params={"R":[1,None],"W":[1,None],"S":[0,3]}
    row,col=["idx",0],["idx",1]
    row_start=["+","S",["*",row,"W"]]
    address=["+",row_start,col]
    prefix=["mod",["-",0,row_start],4]
    tail=["-","W",["mod",["+",row_start,"W"],4]]
    block=["*",4,["div",address,4]]
    root={"storage":"allocation","offset":"S","shape":["R","W"]}
    def guarded(pred): return dict(root,ops=[{"op":"mask","predicate":pred}])
    head=guarded(["<",col,prefix])
    # Full absolute-alignment block containing this scalar must lie entirely
    # within this row. This formula does not use either peel boundary.
    body=guarded(["and",["<=",row_start,block],["<=",["+",block,4],["+",row_start,"W"]]])
    tail_raw=guarded(["<=",tail,col])
    tail_safe=guarded(["and",["<=",prefix,col],["<=",tail,col]])
    def part(end): return dict(check="partition",parameters=params,target=root,pieces=[head,body,end])
    start=guarded(["and",["=",["mod",address,4],0],["<=",["+",col,4],"W"]])
    def access(v,n): return {"view":v,"element_bytes":4,"access_bytes":n}
    vector=access(start,16)
    cap=["*",4,["+","S",["*","W","R"]]]
    return {"exact":part(tail_safe),"overlapping-peels":part(tail_raw),
            "aligned":{"check":"byte_aligned","parameters":params,"access":vector,"alignment":16},
            "bounded":{"check":"byte_bounds","parameters":params,"access":vector,"capacity_bytes":cap},
            "unique":{"check":"byte_unique","parameters":params,"access":vector},
            "prefix-disjoint":{"check":"byte_disjoint","parameters":params,"left":access(head,4),"right":vector},
            "tail-disjoint":{"check":"byte_disjoint","parameters":params,"left":access(tail_safe,4),"right":vector}}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--timeout-ms",type=int,default=3000)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    rows={}
    for name,spec in models().items():
        result=verify(spec,a.timeout_ms)
        if result.status=="refuted": assert replay_refutation(spec,result.witness)
        rows[name]=dict(status=result.status,reason=result.reason,witness=result.witness)
        print(name,result.status,result.reason,flush=True)
    if a.output: a.output.write_text(json.dumps(rows,indent=2)+"\n")
