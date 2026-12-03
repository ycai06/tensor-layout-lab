"""FP32 vector bodies and Q/K subviews sharing one packed allocation."""
import argparse
import json
from pathlib import Path

from layoutlab.oracle import replay_refutation
from layoutlab.verify import verify
from research.qkv import documents


def vectors(full,padded):
    params={"R":[1,None],"W":[1,None]}
    pitch="W"
    where=[]
    if padded:
        params["K"]=[1,None]
        pitch=["*",4,"K"]
        where=[["<=","W",pitch]]
    # The selected lane supplies the predicate. Choosing the last lane makes
    # a 4-element access live only when that lane exists. Subtract its lane
    # number from the ideal root offset to address the first element.
    lane=3 if full else 0
    view={"shape":["R","W"],"storage":"rows","strides":[pitch,1],"offset":-lane,
          "ops":[{"op":"tile","axis":1,"size":4},
                 {"op":"slice","axis":2,"start":lane,"step":1,"count":1},
                 {"op":"merge","axis":1}]}
    desc={"view":view,"element_bytes":4,"access_bytes":16}
    args={"parameters":params,"where":where,"access":desc}
    return {"bounds":dict(args,check="byte_bounds",capacity_bytes=["*",4,["*","R",pitch]]),
            "unique":dict(args,check="byte_unique"),
            "aligned":dict(args,check="byte_aligned",alignment=16)}


def qkv_bytes(wrong):
    doc=documents()["correct"]
    q={**doc["right"],"offset":0}
    k={**doc["right"],"offset":127 if wrong else 128}
    return {"check":"byte_disjoint","parameters":doc["parameters"],
            "left":{"view":q,"element_bytes":4},"right":{"view":k,"element_bytes":4}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--examples",type=Path)
    a=p.parse_args()
    cases={}
    for full,pad,name in [(False,False,"first-lane"),(True,False,"full-vector"),(True,True,"pitched")]:
        for prop,spec in vectors(full,pad).items():
            cases[name+"-"+prop]=spec
    cases["packed-qk"]=qkv_bytes(False)
    cases["shifted-qk"]=qkv_bytes(True)
    results={}
    for name,spec in cases.items():
        result=verify(spec,5000)
        if result.status=="refuted":
            assert replay_refutation(spec,result.witness),(name,result.witness)
        results[name]=dict(status=result.status,reason=result.reason,witness=result.witness)
        if a.examples and name in {"first-lane-bounds","pitched-aligned","packed-qk"}:
            (a.examples/(name+".json")).write_text(json.dumps(spec,indent=2)+"\n")
    report=json.dumps(results,indent=2)+"\n"
    if a.output: a.output.write_text(report)
    print(json.dumps({k:v["status"] for k,v in results.items()},indent=2))


if __name__=="__main__":
    main()
