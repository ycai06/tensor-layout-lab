"""Prove unique PTX writers and inversion of the compiled launch's output ownership."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import z3

from layoutlab.certificate import ROOT,kernel_artifact
from layoutlab.ptx import parse,Executor,resize
from layoutlab.ptx_contract import build
from layoutlab.replay import query_signature,secondary


def make_queries(kernel):
    name=kernel.name
    spec=build(name)
    v=spec.variables
    paths=Executor(kernel,spec.arguments,spec.special).paths()
    row=resize(z3.Concat(v["by"],v["ty"]),64)
    col=resize(z3.Concat(v["bx"],v["tx"]),64)
    transposed=name=="transpose_causal"
    owner_row,group=(col,row) if transposed else (row,col)
    span=spec.spans["dst"]
    dims={k:z3.BitVec(k+"_other",v[k].size()) for k in ["bx","tx","by","ty"]}
    def other(t):
        return z3.substitute(t,*[(v[k],x) for k,x in dims.items()])
    conditions=z3.And(*spec.domain)
    distinct=z3.Or(*(v[k]!=x for k,x in dims.items()))
    another=z3.And(conditions,other(conditions),distinct)
    writes=[]
    form=[]
    for path in paths:
        stores=[e for e in path.events if e.kind=="write"]
        if len(stores)>1:
            form.append(path.condition)
        for e in stores:
            owner_matches=z3.And(e.address.base=="dst",
                                 span.covers(e,spec.capacities["dst"]),
                                 span.row==owner_row,span.column==group*span.words,
                                 z3.URem(span.pitch,span.words)==0)
            form.append(z3.And(path.condition,z3.Not(owner_matches)))
            writes.append((path.condition,e))
    aliases=[]
    for p,a in writes:
        for q,b in writes:
            start1,start2=resize(a.address.offset,65),resize(other(b.address.offset),65)
            aliases.append(z3.And(p,other(q),z3.ULT(start1,start2+b.width),z3.ULT(start2,start1+a.width)))
    # Independent target row/group. Reconstruct block and lane, including the
    # orientation change in transpose, and prove the resulting thread is launched.
    tr,tg=(z3.BitVec(k,64) for k in ("target_row","target_group"))
    r,c=(tg,tr) if transposed else (tr,tg)
    physical={"tx":z3.Extract(4,0,c),"bx":z3.Extract(12,5,c),
              "ty":z3.Extract(1,0,r),"by":z3.Extract(11,2,r)}
    def inverse(e):
        return z3.substitute(e,*[(v[k],p) for k,p in physical.items()])
    legal=z3.And(z3.ULT(tr,span.height),z3.ULT(tg,z3.UDiv(span.pitch,span.words)))
    should_store=z3.ULE(c+resize(v["rows"],64),r+resize(v["cols"],64)) if transposed else z3.BoolVal(True)
    stores=z3.Or(*(p for p,_ in writes))
    # The input constraints are independent of the chosen thread. existential
    # bx/by here represent any legal launch, separate from the inverse candidate.
    return {
        "writer_form":z3.And(conditions,z3.Or(*form)),
        "same_owner_implies_same_thread":z3.And(another,owner_row==other(owner_row),group==other(group)),
        "inverse_covers_outputs":z3.And(conditions,legal,z3.Or(z3.Not(inverse(conditions)),
                            inverse(owner_row)!=tr,inverse(group)!=tg,inverse(stores)!=should_store)),
        "direct_byte_alias":z3.And(another,z3.Or(*aliases)),
    }


def audit(ptx,directory,replay,cvc5,ms):
    data=ptx.read_bytes()
    stats=Counter()
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        stage=Path(tmp)/"bundle"
        stage.mkdir()
        out=directory if replay else stage
        info=dict(ptx_sha256=sha256(data).hexdigest(),checks={})
        for name,kernel in parse(data.decode()).items():
            for prop,violation in make_queries(kernel).items():
                label=name+"-"+prop
                solver=z3.Solver()
                solver.set(timeout=ms)
                solver.add(violation)
                status=str(solver.check())
                smt=solver.to_smt2()
                file=out/(label+".smt2")
                if replay:
                    if query_signature(file.read_text())!=query_signature(smt):
                        raise ValueError("Changed ownership query")
                else:
                    file.write_text(smt)
                if status!="unsat" and (prop!="direct_byte_alias" or status=="sat"):
                    raise ValueError(f"Unexpected {status} in {label}")
                stats["z3_"+status]+=1
                record={"z3":status}
                if cvc5:
                    value,note=secondary(file.read_text(),ms,cvc5)
                    if value in ("sat","error"):
                        raise ValueError(f"{label} {value} {note}")
                    record["cvc5"]=value
                    stats["second_"+value]+=1
                info["checks"][label]=record
        kernel_artifact({"lemmas":["same_byte_same_owner","each_dense_byte_has_group"]},
                        (ROOT/"proofs/PtxOwnership.v").read_text(),out/"row-ownership",replay)
        if replay:
            old=json.loads((out/"manifest.json").read_text())
            if old["ptx_sha256"]!=info["ptx_sha256"] or old["checks"].keys()!=info["checks"].keys():
                raise ValueError("Changed ownership manifest")
            expected_queries={k+".smt2" for k in info["checks"]}
            if {p.name for p in directory.glob("*.smt2")}!=expected_queries:
                raise ValueError("Ownership archive query set differs")
            for key,entry in old["checks"].items():
                if entry["z3"] not in ("unsat","unknown") or (entry["z3"]=="unknown" and not key.endswith("direct_byte_alias")):
                    raise ValueError("Invalid previous result")
        else:
            (out/"manifest.json").write_text(json.dumps(info,indent=2)+"\n")
            if directory.exists(): raise ValueError("Select a new evidence directory")
            out.rename(directory)
    return dict(stats)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ptx",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--cvc5",type=Path)
    p.add_argument("--timeout-ms",type=int,default=2500)
    a=p.parse_args()
    print(json.dumps(audit(a.ptx,a.directory,a.replay,a.cvc5,a.timeout_ms)))
