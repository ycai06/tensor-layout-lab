"""Exhaust finite parameter domains for independent transformations and their near misses."""
import argparse
from collections import Counter
import copy
from itertools import product
import json
from math import prod
from pathlib import Path
import random
from time import monotonic

from layoutlab.oracle import check_domain, enumerate_view, expr, OracleLimit, replay_refutation
from layoutlab.verify import verify


def fixture(rng, i):
    n,w="N","W"
    idx=lambda j:["idx",j]
    off, row_stride, col_stride = rng.randrange(-3,9), rng.choice([-7,-2,0,1,3,8,"W"]), rng.choice([-2,-1,0,1,2])
    root={"shape":[n,w],"strides":[row_stride,col_stride],"offset":off,"storage":"arena"}
    def stage(**fields): return fields
    def append(view,*ops): return dict(view, ops=[*view.get("ops",[]),*ops])
    flip=stage(op="slice",axis=0,start=["-",n,1],step=-1,count=n)
    mask=lambda pred:stage(op="mask",predicate=pred)
    trans=stage(op="permute",order=[1,0])
    family=i%8
    if family==0:
        left=append(root,flip,flip); right=root
    elif family==1:
        left=append(root,stage(op="pad",axis=0,left=w,right=["+",w,1]),
                    stage(op="slice",axis=0,start=w,step=1,count=n)); right=root
    elif family==2:
        size=rng.randint(2,5)
        left=append(root,stage(op="tile",axis=0,size=size),stage(op="merge",axis=0),
                    stage(op="slice",axis=0,start=0,step=1,count=n)); right=root
    elif family==3:
        bits=rng.randint(1,2)
        root=dict(root,shape=[n,["*",2**bits,w]])
        sw=stage(op="swizzle",axis=1,source=0,bits=bits)
        keep=mask(["=",["mod",idx(0),3],rng.randrange(3)])
        left=append(root,sw,keep,sw); right=append(root,keep)
    elif family==4:
        shift,period=rng.randrange(-3,4),rng.randrange(2,5)
        def pred(a,b): return ["<=",["mod",["+",idx(a),shift],period],["mod",idx(b),period]]
        left=append(root,mask(pred(0,1)),trans);right=append(root,trans,mask(pred(1,0)))
    elif family==5:
        left=append(root,flip)
        right=dict(root,strides=[["-",0,row_stride],col_stride],offset=["+",off,["*",row_stride,["-",n,1]]])
    elif family==6:
        left=append(dict(root,shape=[1,w]),stage(op="broadcast",axis=0,size=n))
        right=dict(root,strides=[0,col_stride])
    else:
        # Pushing a signed index comparison through a reversal changes its coordinate.
        cut=rng.randrange(-1,5)
        left=append(root,mask(["<",idx(0),cut]),flip)
        right=append(root,flip,mask(["<",["-",["-",n,1],idx(0)],cut]))
    fault=rng.randrange(8)
    right=copy.deepcopy(right)
    if fault==1:
        right["offset"]=["+",right["offset"],1]
    elif fault==2:
        right["storage"]="second"
    elif fault==3:
        right=append(right,mask(["not",["=",idx(0),["-",n,1]]]))
    elif fault==4:
        # Mismatched storage disappears on a fully masked view.
        right["storage"]="second"; left,right=(append(v,mask(False)) for v in (left,right))
    elif fault==5:
        # Even two empty read maps observe a changed logical shape.
        left=append(left,mask(False));right=append(right,mask(False),stage(op="pad",axis=0,left=1,right=0))
    elif fault==6:
        # A nonsensical source parameter must still be diagnosed behind a mask.
        right=append(right,mask(False),stage(op="slice",axis=0,start=n,step=1,count=1))
    action=rng.choices(["equivalent","injective","in_bounds"],weights=[6,2,2])[0]
    s={"check":action,"parameters":{"N":[rng.choice([0,1,1,1,2]),rng.randrange(3,7)],
                                    "W":[1,rng.randrange(2,6)]}}
    where=rng.choice([[],[],[["<=",1,n]],[["<",n,w]],[["=",["+",n,1],w]],[["<",w,0]]])
    if where:s["where"]=where
    if action=="equivalent":s.update(left=left,right=right)
    else:
        s["layout"]=rng.choice((left,right))
        if action=="in_bounds":s["capacity"]=rng.choice((0,20,100,["+",["*",n,w],off]))
    return s,family,fault


def finite(spec):
    tally=Counter()
    names=list(spec["parameters"])
    values=[range(a,b+1) for a,b in spec["parameters"].values()]
    for point in product(*values):
        params=dict(zip(names,point))
        try: check_domain(spec,params)
        except ValueError:continue
        tally["valuations"]+=1
        try:
            if spec["check"]=="equivalent":
                left,right=(enumerate_view(spec[key],params) for key in ("left","right"))
                tally["logical_cells"]+=prod(left.shape)+prod(right.shape)
                truth=left.shape==right.shape and left.cells==right.cells
            else:
                view=enumerate_view(spec["layout"],params)
                tally["logical_cells"]+=prod(view.shape)
                addresses=[n for _,n in view.cells.values()]
                if spec["check"]=="injective":
                    truth=len(addresses)==len(set(addresses))
                else:
                    cap=expr(spec["capacity"],params)
                    if cap<0:raise ValueError("Negative capacity")
                    truth=all(0<=a<cap for a in addresses)
            tally["valid" if truth else "counterexample"]+=1
        except OracleLimit:raise
        except ValueError:tally["malformed"]+=1
    truth=("invalid" if tally["malformed"] or not tally["valuations"] else
           "refuted" if tally["counterexample"] else "proved")
    return truth,tally


def campaign(seed,count,run_isl=False):
    if run_isl:
        from layoutlab.polyhedral import verify_polyhedral
    rng=random.Random(seed)
    totals,reverse,forward,families,faults=Counter(),Counter(),Counter(),Counter(),Counter()
    started=monotonic()
    for i in range(count):
        s,family,fault=fixture(rng,i)
        truth,t=finite(s); totals.update(t);families[family]+=1;faults[fault]+=1
        a=verify(s,1500)
        if a.status not in (truth,"unknown"):
            raise AssertionError((i,s,truth,a.status,a.reason))
        if a.status=="refuted" and not replay_refutation(s,a.witness):
            raise AssertionError((i,s,a.witness))
        reverse[truth+"/"+a.status]+=1
        if run_isl:
            b=verify_polyhedral(s)
            if b["status"] not in (truth,"unsupported","unknown"):
                raise AssertionError((i,s,truth,b))
            if b["status"]=="refuted" and not replay_refutation(s,b["witness"]):
                raise AssertionError((i,s,b))
            forward[truth+"/"+b["status"]]+=1
    return {"seed":seed,"specifications":count,"finite_oracle":dict(totals),"smt":dict(reverse),
            "isl":dict(forward),"transform_families":dict(families),"variation_counts":dict(faults),
            "seconds":monotonic()-started}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=984631)
    p.add_argument("--count",type=int,default=800)
    p.add_argument("--isl",action="store_true")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=campaign(a.seed,a.count,a.isl)
    if a.output:a.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
