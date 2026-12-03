"""Independent Hermite-form consistency decisions for integer coefficient fits."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
from sympy import Matrix,zeros
from sympy.matrices.normalforms import hermite_normal_form
from layoutlab.integer_fit import IntegralFit,check_certificate,dot


def campaign(seed,count):
    rng=random.Random(seed)
    stats=Counter()
    for i in range(count):
        n,m=rng.randrange(8),rng.randrange(1,12)
        A=[[rng.randint(-10,10) for _ in range(n)] for _ in range(m)]
        planted=[rng.randint(-8,8) for _ in range(n)]
        b=[dot(r,planted) for r in A] if i%2 else [rng.randint(-25,25) for _ in range(m)]
        if i%7==0: A[-1]=[0]*n
        fit=IntegralFit(n)
        retained=[];outputs=[]
        for row,value in zip(A,b):
            action=fit.restrict(row,value)
            if action!="redundant": retained.append(row);outputs.append(value)
            if fit.obstruction: break
        if not check_certificate(retained,outputs,fit.certificate(),n): raise AssertionError((A,b))
        mat=Matrix(A) if n else zeros(m,0)
        possible=hermite_normal_form(mat)==hermite_normal_form(mat.row_join(Matrix(b)))
        if possible!=(fit.obstruction is None): raise AssertionError((A,b))
        if possible:
            base,dirs=fit.family()
            if any(dot(r,base)!=y or any(dot(r,d) for d in dirs) for r,y in zip(A,b)): raise AssertionError("Basis violates input")
            if len(dirs)!=n-mat.rank(): raise AssertionError("Incorrect nullity")
        stats["feasible" if possible else fit.obstruction["kind"]]+=1
    return {"seed":seed,"cases":count,"sympy":"Hermite column normal form","outcomes":dict(stats)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--count",type=int,default=1200)
    p.add_argument("--seed",type=int,default=19721)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    text=json.dumps(campaign(a.seed,a.count),indent=2)+"\n"
    if a.output: a.output.write_text(text)
    print(text,end="")
