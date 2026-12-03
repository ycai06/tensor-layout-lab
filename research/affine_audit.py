"""Compare the complete synthesized integer family with all finite materialized reads."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import z3

from layoutlab.affine_fit import artifact,solve
from layoutlab.integer_fit import dot
from layoutlab.oracle import enumerate_view
from research.affine_cases import cases
from research.differential import case


def campaign(seed,count):
    rng=random.Random(seed)
    stats=Counter()
    for i in range(count):
        view=case(rng)
        v=enumerate_view(view,{})
        if i%3:
            j=rng.randrange(len(v.shape))
            view["ops"].append({"op":"mask","predicate":["=",["mod",["idx",j],3],rng.randrange(3)]})
            v=enumerate_view(view,{})
        fs=[{"axis":a,"scale":1} for a in [None,*range(len(v.shape))]]
        if i%4==0:
            fs.append({"axis":fs[-1]["axis"],"scale":-2})
        if i%5==0: fs=fs[1:]
        spec={"check":"affine_fit","layout":view,"features":fs}
        result,queries=solve(spec)
        if result["status"] not in ("proved","impossible"): raise AssertionError(result)
        x=[z3.Int(f"w{k}") for k in range(len(fs))]
        obs=z3.And(*(dot(x,[f["scale"]*(1 if f["axis"] is None else pt[f["axis"]]) for f in fs])==a
                     for pt,(_,a) in v.cells.items()))
        if result["status"]=="impossible": candidate=z3.BoolVal(False)
        else:
            cert=result["coordinates"]
            candidate=z3.And(*(dot(r,x)==k for r,k in zip(cert["W"],cert["fixed"])))
        oracle=z3.Solver()
        oracle.set(timeout=3000)
        oracle.add(z3.Xor(obs,candidate))
        if oracle.check()!=z3.unsat: raise AssertionError((spec,result))
        rounds=sum(q["name"]=="affine_family" for q in queries)
        if rounds>len(fs)+1: raise AssertionError("Exceeded rank bound")
        stats.update(cases=1,live_observations=len(v.cells),family_queries=rounds)
        stats[result["status"]]+=1
    return {"seed":seed,"campaign":dict(stats)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--count",type=int,default=300)
    p.add_argument("--seed",type=int,default=86107)
    p.add_argument("--evidence",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--cvc5",type=Path)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=campaign(a.seed,a.count)
    if a.evidence:
        if not a.replay: a.evidence.mkdir(exist_ok=True,parents=True)
        selected={}
        for name,spec in cases().items():
            ans,queries=artifact(spec,a.evidence/name,a.replay,5000,a.cvc5)
            selected[name]={"status":ans["status"],"samples":len(ans["samples"]),"queries":queries}
        result["selected"]=selected
    text=json.dumps(result,indent=2)+"\n"
    if a.output:a.output.write_text(text)
    print(json.dumps(result["campaign"]))
