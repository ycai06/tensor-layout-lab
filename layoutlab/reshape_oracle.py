"""Independent finite reshape oracle, walking coordinates with an odometer."""
from math import prod
from .oracle import check_domain,expr,OracleLimit


def indices(dims,order):
    if 0 in dims: return
    rank=len(dims)
    x=[0]*rank
    axes=range(rank-1,-1,-1) if order=="C" else range(rank)
    while True:
        yield tuple(x)
        for j in axes:
            x[j]+=1
            if x[j]<dims[j]: break
            x[j]=0
        else: return


def enumerate_reshape(spec,params,limit=65536):
    check_domain(spec,params)
    old=[expr(d,params) for d in spec["source"]["shape"]]
    new=[expr(d,params) for d in spec["target_shape"]]
    if any(n<0 for n in old+new): raise ValueError("Negative extent")
    if prod(old)!=prod(new): return {"possible":False}
    if prod(old)>limit: raise OracleLimit("Reshape oracle table too large")
    src=spec["source"]
    strides=[expr(s,params) for s in src["strides"]] if "strides" in src else [prod(old[j+1:]) for j in range(len(old))]
    offset=expr(src.get("offset",0),params)
    order=spec.get("order","C")
    observed={y:offset+sum(i*s for i,s in zip(x,strides,strict=True)) for x,y in
              zip(indices(old,order),indices(new,order),strict=True)}
    target=[]
    for j,d in enumerate(new):
        point=tuple(int(k==j) for k in range(len(new)))
        target.append(observed[point]-offset if d>1 and observed else 0)
    valid=all(offset+sum(i*s for i,s in zip(y,target,strict=True))==addr for y,addr in observed.items())
    return {"possible":valid,"strides":target,"cells":len(observed)}
