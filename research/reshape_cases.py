"""Deterministic small signed/broadcast reshape cases and symbolic boundary studies."""
from math import prod
import random


def generate(rng):
    rank=rng.randrange(5)
    shape=[rng.randint(1,5) for _ in range(rank)]
    if rank and rng.randrange(10)==0:
        shape[rng.randrange(rank)]=0
    order=rng.choice(["C","F"])
    if rng.randrange(2):
        strides=[rng.randint(-6,9) for _ in shape]
    else:
        step=rng.choice([-3,-1,0,1,1,2])
        strides=[0]*rank
        for i in (reversed(range(rank)) if order=="C" else range(rank)):
            strides[i]=step
            step=step*shape[i]
            if rng.randrange(4)==0: step+=rng.choice([-2,1,4])
    size=prod(shape)
    mode=rng.randrange(5)
    if mode==0:
        target=list(shape)
        rng.shuffle(target)
    elif mode==1:
        target=[size]
    elif mode==2:
        target=shape.copy()
        if target: target=[prod(target[:1]),prod(target[1:])]
    elif not size:
        target=[rng.randrange(6),0,rng.randrange(6)]
    else:
        target=[]
        rem=size
        for _ in range(rng.randrange(4)):
            f=rng.choice([d for d in range(1,rem+1) if rem%d==0])
            target.append(f)
            rem//=f
        if rem!=1 or rng.randrange(2): target.append(rem)
        rng.shuffle(target)
    if rng.randrange(4)==0: target.insert(rng.randrange(len(target)+1),1)
    return {"check":"reshape_view","order":order,"source":{"shape":shape,"strides":strides,"offset":rng.randint(-5,5)},
            "target_shape":target}


def symbolic():
    def make(shape,strides,target,params,order="C",where=()):
        spec={"check":"reshape_view","source":{"shape":shape,"strides":strides},"target_shape":target,"parameters":params,"order":order}
        if where: spec["where"]=list(where)
        return spec
    N={"N":[0,None]}
    return {
        "qkv-merge":make(["B","T",4,32],[["*","T",384],384,32,1],["B","T",128],{"B":[0,None],"T":[0,None]}),
        "qkv-flatten":make(["B","T",4,32],[["*","T",384],384,32,1],[["*",["*","B","T"],128]],{"B":[0,None],"T":[0,None]}),
        "symbolic-singleton":make(["N",1,3],[3,["*","N","N"],1],[["*","N",3]],N),
        "reversed":make([2,"N",3],[["*",-3,"N"],-3,-1],[["*","N",6]],N),
        "broadcast-chunk":make(["N",2,3],[0,3,1],["N",6],N),
        "size-one-conditional":make([2,"N"],[7,1],[["*",2,"N"]],{"N":[0,1]}),
        "one-gap":make([2,"N"],[7,1],[["*",2,"N"]],{"N":[0,7]}),
        "fortran-pitched":make([2,3,"N"],[1,2,16],[6,"N"],N,"F"),
        "volume":make(["N",2],[2,1],["N",3],{"N":[1,None]}),
        "product-condition":make(["A","B",2],[["*",["*","B",2],-1],-2,-1],["C",2],
                                 {"A":[1,None],"B":[1,None],"C":[1,None]},where=[["=","C",["*","A","B"]]]),
        "invalid":make([["-","N",1],2],[2,1],[["*",2,["-","N",1]]],N),
    }
