"""Replay minimum barrier counts, constructive schedules, SMT bounds and parametric Coq proofs."""
import argparse
from collections import Counter
from dataclasses import asdict
from itertools import product
import json
from pathlib import Path
import tempfile
import z3

from layoutlab.certificate import ROOT,kernel_artifact
from layoutlab.replay import secondary,query_signature
from layoutlab.ring_schedule import optimal,construct,minimum_barriers,check,expand,shorter_query
from layoutlab.shared import verify_shared,replay
from research.shared_schedules import Tile

SELECTED=((8,4,0),(8,4,1),(8,4,2),(8,4,3),(8,4,4),(11,3,0),(11,3,2),(16,4,0),(16,4,3),(2,4,4))


def campaign():
    counts=Counter()
    for t,s,l in product(range(1,35),range(1,9),range(10)):
        b=minimum_barriers(t,s,l)
        exhaustive=optimal(t,s,l)
        if b!=(None if exhaustive is None else len(exhaustive)-1): raise AssertionError((t,s,l))
        plan=construct(t,s,l)
        if plan is not None:
            if not check(t,s,l,plan) or b!=len(plan)-1: raise AssertionError((t,s,l))
            counts["optimal"]+=1
        else:
            counts["infeasible"]+=1
    for t,s,l in product(range(1,9),range(1,5),range(5)):
        b=minimum_barriers(t,s,l)
        # For an infeasibility decision any valid schedule can be compressed
        # to <=3*t productive phase changes, since each raises one bounded counter.
        solver=shorter_query(t,s,l,b-1 if b is not None else 3*t)
        solver.set(timeout=3000)
        result=solver.check()
        if result!=z3.unsat: raise AssertionError((t,s,l,result))
        counts["independent_smt_lower_bounds"]+=1
    return dict(counts)


def audit(directory,replaying,cvc5):
    counts=campaign()
    record={"campaign":counts,"selected":{},"large_analytical":{}}
    for l in (0,1,3,7,8):
        record["large_analytical"][str(l)]=minimum_barriers(10**30+7,8,l)
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        stage=Path(tmp)/"proofs"
        stage.mkdir()
        out=directory if replaying else stage
        for t,s,l in SELECTED:
            key=f"t{t}-s{s}-l{l}"
            b=minimum_barriers(t,s,l)
            plan=construct(t,s,l)
            q=shorter_query(t,s,l,b-1 if plan else 3*t)
            q.set(timeout=8000)
            status=str(q.check())
            if status!="unsat": raise AssertionError((key,status))
            smt=q.to_smt2()
            f=out/(key+".smt2")
            if replaying:
                if query_signature(f.read_text())!=query_signature(smt): raise ValueError("Changed lower bound query")
            else: f.write_text(smt)
            if cvc5:
                second,note=secondary(f.read_text(),8000,cvc5)
                if second!="unsat": raise ValueError(f"{key}: {second} {note}")
            result={"barriers":b,"shorter":"unsat"}
            if plan:
                spec=expand(Tile(2,4,4,1,2),t,s,l,plan,valid_words=t*32-3)
                check_result=verify_shared(spec)
                if check_result["status"]!="proved" or not replay(spec,check_result): raise AssertionError(key)
                result.update(phases=[asdict(p) for p in plan],schedule_check=check_result)
            record["selected"][key]=result
        for stem in ("SharedRing","RingOpt"):
            kernel_artifact({"library":stem},(ROOT/f"proofs/{stem}.v").read_text(),out/stem,replaying)
        manifest=out/"audit.json"
        if replaying:
            if json.loads(manifest.read_text())!=record: raise ValueError("Ring report differs")
            if {p.stem for p in out.glob("*.smt2")}!=set(record["selected"]): raise ValueError("Unexpected solver query set")
        else:
            manifest.write_text(json.dumps(record,indent=2)+"\n")
            if directory.exists(): raise ValueError("Select a new evidence directory")
            out.rename(directory)
    return counts


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--cvc5",type=Path)
    a=p.parse_args()
    print(json.dumps(audit(a.directory,a.replay,a.cvc5)))
