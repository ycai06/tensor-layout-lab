"""Trace the GELU launch and a warp-per-row norm-gradient address map.

The first axes enumerate physical blocks and threads. The last norm axis
enumerates the lane's loop iterations within a rectangular envelope.
"""
import argparse
import json
from pathlib import Path

from layoutlab.oracle import replay_refutation
from layoutlab.verify import verify


class Instructions(list):
    def emit(self,name,op,**args):
        self.append(dict(id=name,op=op,**args))
        return name

    def const(self,name,value,t="i32"):
        return self.emit(name,"const",type=t,value=value)

    def param(self,name,label,t="i32"):
        return self.emit(name,"param",type=t,parameter=label)

    def coord(self,name,axis,t="u32"):
        return self.emit(name,"coord",type=t,axis=axis)

    def binary(self,name,op,a,b,**guard):
        return self.emit(name,op,a=a,b=b,**guard)

    def cast(self,name,arg,t="i32"):
        return self.emit(name,"cast",arg=arg,type=t)


def gelu(max_n,rounding="original",omit_tail=False):
    host=Instructions()
    host.param("n","N")
    host.const("threads",256)
    if rounding=="original":
        host.const("extra",255)
        host.binary("rounded","add","n","extra")
        host.binary("blocks","div","rounded","threads")
    elif rounding=="wide":
        host.cast("wide","n","i64")
        host.const("extra",255,"i64")
        host.cast("divisor","threads","i64")
        host.binary("rounded","add","wide","extra")
        host.binary("blocks","div","rounded","divisor")
    elif rounding=="floor":
        host.binary("blocks","div","n","threads")
    else: raise ValueError("Unknown rounding")
    p=Instructions()
    p.coord("block",0)
    p.coord("thread",1)
    p.const("stride",256,"u32")
    p.binary("base","mul","block","stride")
    p.binary("offset","add","base","thread")
    p.cast("i","offset")
    p.param("n","N")
    if omit_tail: p.const("live",True,"bool")
    else: p.binary("live","lt","i","n")
    return {"check":"lowering","parameters":{"N":[1,max_n]},
            "layout":{"shape":["N"],"ops":[{"op":"tile","axis":0,"size":256}]},
            "geometry":{"instructions":host,"shape":["blocks","threads"]},
            "program":{"instructions":p,"live":"live","element":"i"}}


def norm_gradient(max_width=None):
    host=Instructions()
    host.param("r","R")
    host.param("w","W")
    host.const("extra",3)
    host.const("four",4)
    host.const("threads",128)
    host.binary("rows","add","r","extra")
    host.binary("blocks","div","rows","four")
    host.const("one",1)
    host.const("warp",32)
    host.binary("lastColumn","sub","w","one")
    host.binary("lastChunk","div","lastColumn","warp")
    host.binary("chunks","add","lastChunk","one")
    p=Instructions()
    p.coord("block",0)
    p.coord("thread",1)
    p.coord("chunk",2,"i32")
    p.const("four",4,"u32")
    p.const("warp",32,"u32")
    p.binary("warpInBlock","div","thread","warp")
    p.binary("baseWarp","mul","block","four")
    p.binary("warpId","add","baseWarp","warpInBlock")
    p.cast("row","warpId")
    p.binary("laneId","rem","thread","warp")
    p.cast("lane","laneId")
    p.param("r","R")
    p.param("w","W")
    p.binary("hasRow","lt","row","r")
    p.binary("base","mul","row","w",when="hasRow")
    p.const("stride",32)
    p.binary("delta","mul","chunk","stride")
    p.binary("column","add","lane","delta")
    p.binary("hasColumn","lt","column","w")
    p.binary("live","and","hasRow","hasColumn")
    p.binary("element","add","base","column",when="live")
    p.binary("afterIteration","add","column","stride",when="live")
    return {"check":"lowering","parameters":{"R":[1,2**31-1],"W":[1,max_width or 2**31-1]},
            "where":[["<",["*","R","W"],2**31-255]],
            "layout":{"shape":["R","W"],"ops":[
                 {"op":"tile","axis":0,"size":4},{"op":"tile","axis":2,"size":32},
                 {"op":"permute","order":[0,1,3,2]},{"op":"merge","axis":1}]},
            "geometry":{"instructions":host,"shape":["blocks","threads","chunks"]},
            "program":{"instructions":p,"live":"live","element":"element"}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--examples",type=Path)
    parser.add_argument("--timeout-ms",type=int,default=5000)
    a=parser.parse_args()
    rows=[]
    for name,spec in [("gelu-contract",gelu(2**31-256)),("gelu-relaxed",gelu(2**31-1)),
                      ("gelu-wide-grid",gelu(2**31-1,"wide")),("gelu-floor",gelu(2**31-256,"floor")),
                      ("gelu-tail",gelu(2**31-256,omit_tail=True)),("norm-warp-grid",norm_gradient())]:
        result=verify(spec,a.timeout_ms)
        if result.status=="refuted":
            assert replay_refutation(spec,result.witness),(name,result.witness)
        rows.append(dict(model=name,status=result.status,reason=result.reason,witness=result.witness,
                         queries={q["name"]:q["outcome"] for q in result.queries}))
        if a.examples: (a.examples/(name+".json")).write_text(json.dumps(spec,indent=2)+"\n")
    data=json.dumps(rows,indent=2)+"\n"
    if a.output: a.output.write_text(data)
    print(data,end="")


if __name__=="__main__":
    main()
