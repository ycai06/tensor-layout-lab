"""Archive and replay ownership, copy provenance and an unrestricted placement lower bound."""
import argparse
import json
from pathlib import Path
import shutil
import z3
from .paged_repair import Placement,optimize
from .paged_transition import snapshot,verify_transition
from .replay import ReplayError,query_signature,secondary


def arguments(spec):
    if not isinstance(spec,dict) or set(spec)!={"snapshot","parameters","fresh"}: raise ValueError("invalid repair input")
    return spec["snapshot"],spec["parameters"],spec["fresh"]


def save(spec,directory,timeout):
    if type(timeout) is not int or timeout<1: raise ValueError("invalid timeout")
    result=optimize(*arguments(spec),timeout)
    query=result.pop("optimality_query",None)
    directory.mkdir(parents=True,exist_ok=False)
    try:
        (directory/"spec.json").write_text(json.dumps(spec,indent=2)+"\n")
        if query is not None: (directory/"placement.smt2").write_text(query)
        (directory/"result.json").write_text(json.dumps(dict(result,timeout_ms=timeout),indent=2)+"\n")
    except BaseException:
        shutil.rmtree(directory)
        raise
    return result


def replay(directory,cvc5=None):
    s,params,fresh=arguments(json.loads((directory/"spec.json").read_text()))
    r=json.loads((directory/"result.json").read_text())
    status=r["status"]
    if status not in ("optimal","infeasible","feasible","unknown"): raise ReplayError("unknown repair status")
    if status=="unknown": return {"status":status,"verified":False}
    _,refs=snapshot(s,params,fresh)
    problem=Placement(refs,fresh,False)
    solver=problem.solver(r["timeout_ms"])
    if status!="infeasible":
        validated=verify_transition(s,params,fresh,r["plan"])
        if validated["status"]!="proved": raise ReplayError("repair fails snapshot transition check")
        costs=[validated[k] for k in ("fresh_used","copied_token_slots","remapped_references")]
        if costs!=r["costs"]: raise ReplayError("incorrect cost of repair")
        solver.add(problem.better(costs))
    elif "plan" in r or "costs" in r: raise ReplayError("infeasible archive includes a plan")
    raw=(directory/"placement.smt2").read_text()
    if query_signature(solver.to_smt2())!=query_signature(raw): raise ReplayError("incorrect optimality query")
    answers=[r["optimality_outcome"],str(solver.check())]
    if cvc5: answers.append(secondary(raw,r["timeout_ms"],cvc5)[0])
    if "sat" in answers and "unsat" in answers: raise ReplayError("placement solvers disagree")
    if status in ("optimal","infeasible") and answers[0]!="unsat": raise ReplayError("missing archived lower bound")
    return {"status":status,"verified":all(v=="unsat" for v in answers) and status in ("optimal","infeasible"),
            "costs":r.get("costs"),"lower_bound_answers":answers}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--spec",type=Path)
    p.add_argument("--timeout-ms",type=int,default=3000)
    p.add_argument("--cvc5")
    a=p.parse_args()
    if a.spec: save(json.loads(a.spec.read_text()),a.directory,a.timeout_ms)
    report=replay(a.directory,a.cvc5)
    print(json.dumps(report,indent=2))
    raise SystemExit(0 if report["verified"] else 3)
