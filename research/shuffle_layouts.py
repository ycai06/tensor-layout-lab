"""Derive each warp's register demand from the recorded Triton layout bases."""
import argparse
import json
from pathlib import Path

from layoutlab.routing import Distribution
from layoutlab.shuffle import Warp,optimize
from layoutlab.shufflecert import save,replay


def rows(layout,warp):
    regbits,lanebits,warpbits,ctabits=layout.widths
    if ctabits!=0 or not 0<=warp<1<<warpbits: raise ValueError("Expected a single-CTA distribution")
    return tuple(tuple(layout.logical.apply((((warp<<lanebits)|lane)<<regbits)|reg)
                       for reg in range(1<<regbits)) for lane in range(1<<lanebits))


def run(path,artifacts):
    cases=json.loads(path.read_text())["cases"]
    summaries=[]
    for c in cases:
        source,target=Distribution.parse(c["source"]),Distribution.parse(c["destination"])
        results=[]
        for warp in range(1<<source.widths[2]):
            w=Warp(rows(source,warp),rows(target,warp))
            r=optimize(w,3000)
            results.append({"warp":warp,"status":r["status"],"rounds":r.get("upper")})
            if warp==0 and c["case"] in {"lane-swap","replica-selection"} and artifacts:
                d=artifacts/("triton-"+c["case"])
                spec={"source":list(map(list,w.source)),"destination":list(map(list,w.destination))}
                if not d.exists(): save(spec,d,3000)
                elif json.loads((d/"spec.json").read_text())!=spec: raise ValueError("Existing case differs")
                assert replay(d)["verified"]
        summaries.append({"case":c["case"],"warps":results,"compiled_ptx":c["ptx_communication_opcodes"]})
    return summaries


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--trace",type=Path,default=Path("reports/triton-conversion-rtx5080.json"))
    p.add_argument("--artifacts",type=Path)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=run(a.trace,a.artifacts)
    if a.output: a.output.write_text(json.dumps(result,indent=2)+"\n")
    for row in result: print(row["case"],[(w["status"],w["rounds"]) for w in row["warps"]])
