"""Masked view families exposing affine ambiguity and integer obstructions."""
import json
from pathlib import Path


def cases():
    output={}
    def make(name,view,params=None,features=None):
        s={"check":"affine_fit","layout":view}
        if params is not None: s["parameters"]=params
        if features is not None: s["features"]=[{"axis":j,"scale":scale} for j,scale in features]
        output[name]=s
    idx=lambda j:["idx",j]
    mask=lambda p:{"op":"mask","predicate":p}
    n={"N":[1,None]}
    make("half-rate",{"shape":["N",2],"strides":[1,0],"ops":[{"op":"merge","axis":0},mask(["=",["mod",idx(0),2],0])]},n)
    make("unmasked-step",{"shape":[3,2],"strides":[1,0],"ops":[{"op":"merge","axis":0}]})
    make("diagonal",{"shape":["N","N"],"ops":[mask(["=",idx(0),idx(1)])]},n,
         [(None,1),(0,1),(1,1),(0,"N"),(1,"N")])
    make("suppressed-xor",{"shape":["N",8],"ops":[{"op":"swizzle","axis":1,"source":0,"bits":2},
         mask(["=",["mod",idx(0),4],0])]},n)
    make("invisible",{"shape":["N",4],"ops":[mask(False)]},n)
    make("singleton",{"shape":[1,8],"strides":[91,-2],"offset":17})
    view=json.loads(Path("examples/qkv-correct.json").read_text())["left"]
    make("packed-k",view,{"B":[1,None],"T":[1,None]},[(None,1),(0,"T"),(1,1),(2,1),(3,1)])
    make("packed-k-constant",view,{"B":[1,None],"T":[1,None]})
    return output
