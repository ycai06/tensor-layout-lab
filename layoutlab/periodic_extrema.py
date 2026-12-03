"""Exact signed-stride extrema for a concrete rectangular tensor with a periodic mask."""
import argparse
import json
from math import prod
from pathlib import Path
import z3

from .layout import compile_layout
from .point import PointView
from .verify import coordinates


def extrema(view, params, periods, timeout=3000, limit=4096):
    if len(view["shape"]) != 2 or any(op["op"] not in ("mask","permute") for op in view.get("ops",[])):
        raise ValueError("Expected two root axes with mask or permutation stages")
    if len(periods)!=2 or any(type(p) is not int or p<1 for p in periods):
        raise ValueError("Provide two positive periods in output-axis order")
    if timeout<1 or limit<1:
        raise ValueError("Expected positive analysis limits")
    if any(type(v) is not int for v in params.values()):
        raise ValueError("Parameters must be assigned integer values")
    layout=compile_layout(view,{k:z3.IntVal(v) for k,v in params.items()})
    point=PointView(view, params)
    shape=point.shape
    clipped=[min(n,p) for n,p in zip(shape,periods,strict=True)]
    if prod(clipped)>limit:
        return {"status":"unknown","reason":"occupied residue grid exceeds analysis limit"}, None
    xs,box=coordinates("coord",layout.shape)
    live,_=layout.index(xs)
    reduced,_=layout.index([x%p for x,p in zip(xs,periods,strict=True)])
    solver=z3.Solver()
    solver.set(timeout=timeout)
    solver.add(box,live!=reduced)
    verdict=solver.check()
    query=solver.to_smt2()
    if verdict==z3.unknown:return {"status":"unknown","reason":solver.reason_unknown()},query
    if verdict==z3.sat:
        m=solver.model()
        idx=[m.eval(x,model_completion=True).as_long() for x in xs]
        residual=[x%p for x,p in zip(idx,periods)]
        if (point.read(idx) is None)==(point.read(residual) is None):
            raise AssertionError("Period witness failed concrete replay")
        return {"status":"period_mismatch","index":idx,"representative":residual},query
    strides=[z3.simplify(s).as_long() for s in layout.strides]
    for op in view.get("ops",[]):
        if op["op"]=="permute":
            strides=[strides[i] for i in op["order"]]
    minimum=maximum=None
    live_count=0
    for r in range(clipped[0]):
        for c in range(clipped[1]):
            first=[r,c]
            if point.read(first) is None:continue
            last=[i+p*((n-1-i)//p) for i,p,n in zip(first,periods,shape,strict=True)]
            live_count+=prod((b-a)//p+1 for a,b,p in zip(first,last,periods,strict=True))
            lo=[b if step<0 else a for a,b,step in zip(first,last,strides,strict=True)]
            hi=[a if step<0 else b for a,b,step in zip(first,last,strides,strict=True)]
            low,high=point.read(lo),point.read(hi)
            if low is None or high is None:
                raise AssertionError("Accepted period failed at a corner")
            if minimum is None or low[1]<minimum["address"]:
                minimum={"index":lo,"address":low[1]}
            if maximum is None or high[1]>maximum["address"]:
                maximum={"index":hi,"address":high[1]}
    return {"status":"exact","storage":layout.storage,"shape":list(shape),"live_cells":live_count,
            "tested_residues":prod(clipped),"minimum":minimum,"maximum":maximum},query


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path,help="JSON object containing layout and optional declared parameter domain")
    p.add_argument("--parameters",type=json.loads,default={})
    p.add_argument("--periods",type=int,nargs=2,required=True)
    p.add_argument("--query",type=Path,help="Save the mask-period SMT-LIB query in a new file")
    a=p.parse_args()
    from .oracle import check_domain
    s=json.loads(a.spec.read_text());check_domain(s,a.parameters)
    result,q=extrema(s["layout"],a.parameters,a.periods)
    if a.query and q:
        with a.query.open("x") as f:f.write(q)
    print(json.dumps(result,indent=2))
    raise SystemExit({"exact":0,"period_mismatch":1,"unknown":3}[result["status"]])
