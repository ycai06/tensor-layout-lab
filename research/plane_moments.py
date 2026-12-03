"""Exact signed-moment obstructions to a cover by k affine address formulas."""
import argparse
from functools import reduce
from itertools import chain
import json
from math import gcd
from pathlib import Path


def powers(k):
    return [(a,b,c) for a in range(k+1) for b in range(k+1-a) for c in range(k+1-a-b)
            if (a,b,c)!=(0,0,k)] + [(0,0,k)]


def discover(bits, h, w, k):
    monomials = powers(k)
    points = [(x,y,y^(x%2**bits)) for x in range(h) for y in range(w)]
    basis = {}
    for i,(x,y,z) in enumerate(points):
        values=[x**a*y**b*z**c for a,b,c in monomials]
        weights=[0]*len(points)
        weights[i]=1
        for j,(old,old_weights) in basis.items():
            if not values[j]:
                continue
            common=gcd(old[j],values[j])
            left,right=old[j]//common,values[j]//common
            values=[left*v-right*t for v,t in zip(values,old,strict=True)]
            weights=[left*v-right*t for v,t in zip(weights,old_weights,strict=True)]
            divisor=reduce(gcd,chain(values,weights),0)
            if divisor>1:
                values=[v//divisor for v in values]
                weights=[v//divisor for v in weights]
        pivot=next((j for j,v in enumerate(values) if v),None)
        if pivot==len(monomials)-1:
            return {"bits":bits,"height":h,"width":w,"excluded_count":k,"status":"certified",
                    "samples":[[*pt,v] for pt,v in zip(points,weights) if v],"top_moment":values[-1]}
        if pivot is not None:
            basis[pivot]=values,weights
    return {"bits":bits,"height":h,"width":w,"excluded_count":k,"status":"inconclusive",
            "rank":len(basis),"monomials":len(monomials)}


def check(r):
    k, b, h, w = (r[key] for key in ("excluded_count","bits","height","width"))
    if any(type(i) is not int or i<0 for i in (k,b,h,w)) or r["status"]!="certified":
        raise ValueError("Expected an exact moment certificate")
    ps=r["samples"]
    for x,y,z,weight in ps:
        period=2**b
        if (any(type(i) is not int for i in (x,y,z,weight)) or not (0<=x<h and 0<=y<w)
                or z!=(y//period)*period+((x%period)^(y%period))):
            raise ValueError("Invalid swizzle sample")
    moments=[sum(v*x**a*y**b*z**c for x,y,z,v in ps) for a,b,c in powers(k)]
    if any(moments[:-1]) or moments[-1]==0 or moments[-1]!=r["top_moment"]:
        raise ValueError("Signed observations do not isolate the monic term")
    return {"observations":len(ps),"moments":len(moments),"lower":k+1}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--size",type=int,required=True)
    p.add_argument("--bits",type=int,default=2)
    p.add_argument("--exclude",type=int,required=True)
    p.add_argument("--output",type=Path)
    a=p.parse_args(); r=discover(a.bits,a.size,a.size,a.exclude)
    if r["status"]=="certified":print(check(r))
    else: print(r)
    if a.output:a.output.write_text(json.dumps(r,indent=2)+"\n")
