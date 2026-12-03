"""Create and replay finite direct-shuffle schedule and optimality certificates."""
import argparse
import json
from pathlib import Path
import shutil
import sys

import z3

from .replay import query_signature,secondary,ReplayError
from .shuffle import Warp,optimize,bound_value,budget_query,replay_schedule


def parse(spec):
    if (not isinstance(spec,dict) or set(spec)-{"model"}!={"source","destination"}
            or spec.get("model","direct") not in ("direct","relay")):
        raise ValueError("Expected source and destination register rows")
    return Warp(spec["source"],spec["destination"])


def save(spec,directory,timeout_ms):
    w=parse(spec)
    result=optimize(w,timeout_ms,relay=spec.get("model")=="relay")
    directory.mkdir(parents=True,exist_ok=False)
    try:
        for query in result["queries"]:
            (directory/f'rounds-{query["budget"]}.smt2').write_text(query.pop("smt2"))
        (directory/"spec.json").write_text(json.dumps(spec,indent=2)+"\n")
        result["timeout_ms"]=timeout_ms
        (directory/"result.json").write_text(json.dumps(result,indent=2)+"\n")
    except BaseException:
        shutil.rmtree(directory)
        raise
    return result


def replay(directory,cvc5=None):
    spec=json.loads((directory/"spec.json").read_text())
    w=parse(spec)
    allow_relay=spec.get("model")=="relay"
    result=json.loads((directory/"result.json").read_text())
    if result["status"]=="impossible":
        v,d=result["witness"]["unavailable"],result["witness"]["lane"]
        if (not 0<=d<w.lanes or v not in w.destination[d] or any(v in row for row in w.source)
                or result["queries"] or list(directory.glob("*.smt2"))):
            raise ReplayError("Invalid unreachable demand")
        return {"status":"impossible","verified":True}
    best=result["schedule"]
    if not replay_schedule(w,best,allow_relay) or len(best)!=result["upper"]:
        raise ReplayError("Invalid feasible schedule")
    lower=bound_value(w,result["initial_bound"])
    files=set(directory.glob("*.smt2"))
    outcomes=[]
    unresolved=False
    for record in result["queries"]:
        k=record["budget"]
        if type(k) is not int or k<0: raise ReplayError("Invalid round budget")
        path=directory/f"rounds-{k}.smt2"
        if path not in files: raise ReplayError("Missing or repeated query")
        files.remove(path)
        solver,_,_=budget_query(w,k,result["timeout_ms"],allow_relay)
        raw=path.read_text()
        if query_signature(raw)!=query_signature(solver.to_smt2()):
            raise ReplayError("Schedule encodings differ")
        z3.parse_smt2_string(raw)
        answers=[record["answer"],str(solver.check())]
        if cvc5: answers.append(secondary(raw,result["timeout_ms"],cvc5)[0])
        if "sat" in answers and "unsat" in answers: raise ReplayError("Solvers disagree on schedule feasibility")
        if not set(answers)<={"sat","unsat"}: unresolved=True
        if record["answer"]=="unsat": lower=max(lower,k+1)
        outcomes.append({"budget":k,"outcomes":answers})
    if files: raise ReplayError("Unreferenced shuffle query file")
    if lower!=result["lower"] or lower>len(best): raise ReplayError("Unsupported optimality bound")
    status="optimal" if lower==len(best) else "bounded"
    if result["status"]!=status: raise ReplayError("Incorrect optimality status")
    return {"status":status,"lower":lower,"upper":len(best),"verified":not unresolved,"queries":outcomes}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--spec",type=Path,help="Create a new evidence directory from this specification")
    p.add_argument("--timeout-ms",type=int,default=3000)
    p.add_argument("--cvc5")
    a=p.parse_args()
    try:
        if a.spec: save(json.loads(a.spec.read_text()),a.directory,a.timeout_ms)
        summary=replay(a.directory,a.cvc5)
        print(json.dumps(summary,indent=2))
        sys.exit(0 if summary["verified"] and summary["status"]!="bounded" else 3)
    except (OSError,ValueError,KeyError,TypeError,z3.Z3Exception) as e:
        print(str(e),file=sys.stderr)
        sys.exit(1)
