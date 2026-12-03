"""Discover all integer affine address formulas that agree on the live cells of a tensor view."""
import argparse
import json
from pathlib import Path
import tempfile
import z3

from .integer_fit import IntegralFit,dot,check_certificate
from .layout import compile_layout,expression,fields
from .oracle import check_domain,expr,replay_view
from .replay import query_signature,secondary
from .verify import Investigation,Result,coordinates,number


def terms(spec,rank):
    fs=spec.get("features",[{"axis":a,"scale":1} for a in [None,*range(rank)]])
    if not isinstance(fs,list): raise ValueError("Expected a list of coefficient features")
    for f in fs:
        fields(f,("axis","scale"))
        j=f["axis"]
        if j is not None and (type(j) is not int or not 0<=j<rank):
            raise ValueError("Feature axis outside output rank")
    return fs


def observations(spec,row,fs):
    fields(row, ("parameters", "index", "address", "storage", "feature_values"))
    if (type(row["address"]) is not int or not isinstance(row["feature_values"],list)
            or any(type(v) is not int for v in row["feature_values"])):
        raise ValueError("Sample addresses and features must be integers")
    params,idx=row["parameters"],row["index"]
    check_domain(spec,params)
    tab=replay_view(spec["layout"],params)
    if len(idx)!=len(tab.shape) or any(type(i) is not int or not 0<=i<n for i,n in zip(idx,tab.shape)):
        raise ValueError("Sample lies outside the logical box")
    cell=tab.read(idx)
    if cell is None or cell[1]!=row["address"] or cell[0]!=row["storage"]:
        raise ValueError("Independent read disagrees with sample")
    a=[expr(f["scale"],params)*(1 if f["axis"] is None else idx[f["axis"]]) for f in fs]
    if a!=row["feature_values"]: raise ValueError("Changed feature observation")
    return a,cell[1]


def solve(spec,timeout_ms=5000,samples=None):
    fields(spec,("check","layout"),("features","parameters","where"))
    if spec["check"]!="affine_fit": raise ValueError("Expected affine_fit")
    inv=Investigation(spec.get("parameters",{}),timeout_ms,spec.get("where",[]))
    layout=compile_layout(spec["layout"],inv.env)
    xs,box=coordinates("index",layout.shape)
    live,address=layout.index(xs)
    fs=terms(spec,len(xs))
    a=[expression(f["scale"],inv.env)*(1 if f["axis"] is None else xs[f["axis"]]) for f in fs]
    validation=inv.validate(layout.requirements)
    if validation is not None:
        return {"status":validation.status,"reason":validation.reason,"samples":[]},inv.queries
    fit=IntegralFit(len(fs))
    rows=[]
    while True:
        base,directions=fit.family()
        missing=z3.Or(dot(a,base)!=address,*(dot(a,v)!=0 for v in directions))
        m=inv.search("affine_family",z3.And(box,live,missing))
        if isinstance(m,Result):
            return {"status":"unknown","reason":m.reason,"samples":rows},inv.queries
        if m is None:
            status="proved"
            break
        if samples is None:
            row=inv.witness(m)|{"index":[number(m,x) for x in xs],"address":number(m,address),
                               "storage":layout.storage,"feature_values":[number(m,v) for v in a]}
        else:
            if len(rows)>=len(samples): raise ValueError("Missing archived sample")
            row=samples[len(rows)]
        coeff,value=observations(spec,row,fs)
        if dot(coeff,base)==value and all(dot(coeff,v)==0 for v in directions):
            raise ValueError("Archived sample does not narrow the candidate family")
        rows.append(row)
        action=fit.restrict(coeff,value)
        if action=="redundant": raise RuntimeError("Counterexample was redundant")
        if fit.obstruction is not None:
            status="impossible"
            break
    if samples is not None and len(samples)!=len(rows):
        raise ValueError("Unexpected archived samples")
    cert=fit.certificate()
    if not check_certificate([r["feature_values"] for r in rows],[r["address"] for r in rows],cert,len(fs)):
        raise RuntimeError("Invalid integer system certificate")
    answer={"status":status,"features":fs,"samples":rows,"coordinates":cert}
    if status=="proved": answer.update(base=base,free_directions=directions)
    return answer,inv.queries


def artifact(spec,directory,replaying=False,timeout_ms=5000,cvc5=None):
    if replaying:
        if json.loads((directory/"spec.json").read_text())!=spec: raise ValueError("Different input")
        old=json.loads((directory/"result.json").read_text())
    else:
        if directory.exists(): raise ValueError("Select a new evidence directory")
        old=None
    result,queries=solve(spec,timeout_ms,None if old is None else old["samples"])
    if replaying and old!=result: raise ValueError("Affine evidence differs after regeneration")
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        work=Path(tmp)/"case"; work.mkdir()
        target=directory if replaying else work
        names=[]
        stats=[]
        for i,q in enumerate(queries):
            name=f"{i:02}-{q['name']}.smt2"
            names.append(name)
            file=target/name
            if replaying:
                if query_signature(file.read_text())!=query_signature(q["smt2"]): raise ValueError("Changed affine query")
            else:
                file.write_text(q["smt2"])
            check={"file":name,"z3":q["outcome"]}
            if cvc5:
                out,note=secondary(file.read_text(),timeout_ms,cvc5)
                if out=="error" or (out!="unknown" and q["outcome"] not in (out,"unknown")):
                    raise ValueError(f"Solver disagreement: {out} {note}")
                check["cvc5"]=out
            stats.append(check)
        if replaying:
            archived=json.loads((directory/"queries.json").read_text())
            if [dict(file=x["file"],z3=x["z3"]) for x in archived]!=[dict(file=x["file"],z3=x["z3"]) for x in stats]:
                raise ValueError("Changed query outcomes")
            if {p.name for p in directory.glob("*.smt2")}!=set(names): raise ValueError("Changed affine query manifest")
        else:
            for name,value in (("spec.json",spec),("result.json",result),("queries.json",stats)):
                (work/name).write_text(json.dumps(value,indent=2)+"\n")
            work.rename(directory)
    return result,stats


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--cvc5",type=Path)
    p.add_argument("--timeout-ms",type=int,default=5000)
    a=p.parse_args()
    result,_=artifact(json.loads(a.spec.read_text()),a.directory,a.replay,a.timeout_ms,a.cvc5)
    print(json.dumps({k:v for k,v in result.items() if k in ("status","base","free_directions","reason")},indent=2))
