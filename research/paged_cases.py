"""Model cases for paged append. The declared lengths already include each append."""
from copy import deepcopy
import json
from pathlib import Path
from layoutlab.paged_oracle import concrete,reference
from layoutlab.oracle import replay_refutation
from layoutlab.verify import verify


def cases():
    pool=dict(frames=5,page_size=4,heads=3,dim=8,layout="NHD",storage="combined")
    def spec(*rows): return {"check":"paged_append","pool":pool.copy(),"requests":list(rows)}
    def row(length,append,pages,first=0): return dict(length=length,append=append,pages=pages,first=first)
    result={
        "shared-full": spec(row(5,1,[2,3]),row(6,2,[2,1])),
        "two-appends": spec(row(3,1,[2]),row(3,1,[2])),
        "retained-read": spec(row(3,1,[2]),row(4,0,[2])),
        "unused-suffix": spec(row(3,1,[2]),row(2,0,[2])),
        "cropped-disjoint": spec(row(2,2,[2],2),row(2,0,[2])),
        "cropped-overlap": spec(row(2,2,[2],1),row(2,0,[2])),
        "same-request-reuse": spec(row(5,1,[2,2])),
        "unused-sentinel": spec(row(4,1,[2,-1]),row(0,0,[-1])),
        "live-sentinel": spec(row(5,1,[2,-1])),
        "missing-page": spec(row(5,1,[2])),
        "zero-requests": spec(),
        "invalid-request": spec(row(2,3,[1])),
    }
    symbolic=spec(row(["+","P",1],1,["F","G"]),row(["+","P",1],1,["F","J"]))
    symbolic["parameters"]={"P":[1,None],"F":[0,4],"G":[0,4],"J":[0,4]}
    symbolic["pool"]["page_size"]="P"
    symbolic["where"]=[["<","F","G"],["<","G","J"]]
    result["symbolic-shared"]=symbolic
    mutant=deepcopy(symbolic)
    mutant["where"]=[["<","F","G"],["=","G","J"]]
    result["symbolic-two-appends"]=mutant
    return result


if __name__=="__main__":
    report={}
    for label,spec in cases().items():
        r=verify(spec,1500)
        if r.status=="refuted": assert replay_refutation(spec,r.witness)
        report[label]=dict(status=r.status,reason=r.reason,witness=r.witness)
        if not spec.get("parameters") and r.status not in ("invalid","unknown"):
            assert reference(spec,{})==(r.status=="proved")
    print(json.dumps(report,indent=2))
