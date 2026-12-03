"""Serialize a completed investigation, publishing the result manifest last."""
from importlib.metadata import version
import json
from pathlib import Path
import shutil


def record(result, timeout_ms):
    return {"format":1,"z3_solver":version("z3-solver"),"timeout_ms":timeout_ms,
            "status":result.status,"reason":result.reason,"witness":result.witness,
            "queries":[{"name":q["name"],"expected":q["outcome"]} for q in result.queries]}


def save(directory,spec,result,timeout_ms):
    directory=Path(directory)
    directory.mkdir(parents=True,exist_ok=False)
    try:
        for i,q in enumerate(result.queries):
            (directory/f'{i:02}-{q["name"]}.smt2').write_text(q["smt2"])
        (directory/"spec.json").write_text(json.dumps(spec,indent=2)+"\n")
        tmp=directory/"result.pending"
        tmp.write_text(json.dumps(record(result,timeout_ms),indent=2)+"\n")
        tmp.rename(directory/"result.json")
    except BaseException:
        shutil.rmtree(directory)
        raise
