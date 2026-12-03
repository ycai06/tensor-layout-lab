"""Models of element-offset fragments from the local FP32 CUDA kernel project."""
import argparse
import json
from pathlib import Path

from layoutlab.oracle import replay_refutation
from layoutlab.verify import verify


def row_major(restrict, width="i32"):
    return {"check":"lowering",
            "parameters":{"R":[1,2147483647],"W":[1,2147483647]},
            "where":[["<",["*","R","W"],2**31-255]] if restrict else [],
            "layout":{"shape":["R","W"]},
            "program":{"instructions":[
                {"id":"row","op":"coord","axis":0,"type":width},
                {"id":"column","op":"coord","axis":1,"type":width},
                {"id":"width","op":"param","parameter":"W","type":width},
                {"id":"base","op":"mul","a":"row","b":"width"},
                {"id":"element","op":"add","a":"base","b":"column"},
                {"id":"live","op":"const","type":"bool","value":True}],
                "live":"live","element":"element"}}


def masked(guarded):
    # A right pad has one legitimate read, at offset INT_MAX. An eager
    # addition on the suppressed lane would overflow before a guarded load.
    add={"id":"element","op":"add","a":"base","b":"lane"}
    if guarded:
        add["when"]="live"
    return {"check":"lowering","layout":{"shape":[1],"offset":2**31-1,
            "ops":[{"op":"pad","axis":0,"left":0,"right":1}]},
            "program":{"instructions":[{"id":"base","op":"const","type":"i32","value":2**31-1},
             {"id":"lane","op":"coord","type":"i32","axis":0},
             {"id":"zero","op":"const","type":"i32","value":0},
             {"id":"live","op":"eq","a":"lane","b":"zero"},add],
             "live":"live","element":"element"}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--examples",type=Path)
    a=p.parse_args()
    rows=[]
    for name,spec,expected in [
            ("norm-host-contract",row_major(True),"proved"),
            ("unrestricted-int32",row_major(False),"refuted"),
            ("unrestricted-int64",row_major(False,"i64"),"proved"),
            ("masked-eager",masked(False),"refuted"),
            ("masked-guarded",masked(True),"proved")]:
        result=verify(spec,10000)
        assert result.status==expected,(name,result.reason,result.witness)
        if result.witness:
            assert replay_refutation(spec,result.witness),(name,result.witness)
        rows.append({"model":name,"status":result.status,"reason":result.reason,"witness":result.witness,
                     "queries":{q["name"]:q["outcome"] for q in result.queries}})
        if a.examples:
            (a.examples/(name+".json")).write_text(json.dumps(spec,indent=2)+"\n")
    out=json.dumps(rows,indent=2)+"\n"
    if a.output: a.output.write_text(out)
    print(out,end="")


if __name__ == "__main__":
    main()
