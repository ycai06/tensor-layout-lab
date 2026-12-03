"""Exact no-copy reshaping of rectangular strided views in C or Fortran index order."""
import argparse
from collections import defaultdict
import json
from math import prod
from pathlib import Path
import z3

from .layout import expression,fields,product,SpecError
from .oracle import check_domain,expr
from .verify import Investigation,Result


def schema(spec):
    fields(spec,("check","source","target_shape"),("parameters","where","order"))
    if spec["check"]!="reshape_view" or spec.get("order","C") not in ("C","F"):
        raise SpecError("Expected reshape_view and an explicit C or F traversal order")
    src=spec["source"]
    fields(src,("shape",),("strides","offset"))
    if not isinstance(src["shape"],list) or not isinstance(spec["target_shape"],list):
        raise SpecError("Expected axis lists (an empty list denotes a scalar)")
    if "strides" in src and (not isinstance(src["strides"],list) or len(src["strides"])!=len(src["shape"])):
        raise SpecError("Expected one stride per source axis")


def periods(shape,order):
    """Flat weight per unit coordinate in the chosen traversal."""
    result=[None]*len(shape)
    accum=1
    for j in (reversed(range(len(shape))) if order=="C" else range(len(shape))):
        result[j]=accum
        accum=accum*shape[j]
    return result


def coordinates(flat,shape,order):
    size=prod(shape)
    if not 0<=flat<size: raise ValueError("Flat observation outside the tensor")
    return [(flat//w)%n for n,w in zip(shape,periods(shape,order),strict=True)]


def address(flat,shape,strides,offset,order):
    return offset+sum(x*s for x,s in zip(coordinates(flat,shape,order),strides,strict=True))


def coefficients(shape,strides,order):
    size=prod(shape)
    if not size: return {}
    weights=defaultdict(int)
    for d,s,p in zip(shape,strides,periods(shape,order),strict=True):
        weights[p]+=s
        weights[p*d]-=s*d
    return {k:v for k,v in weights.items() if k<size and v!=0}


def concrete(spec,params):
    schema(spec)
    check_domain(spec,params)
    src=spec["source"]
    old=[expr(d,params) for d in src["shape"]]
    new=[expr(d,params) for d in spec["target_shape"]]
    if any(d<0 for d in (*old,*new)):
        raise ValueError("Negative reshape extent")
    strides=[expr(v,params) for v in src["strides"]] if "strides" in src else periods(old,"C")
    return old,new,strides,expr(src.get("offset",0),params),spec.get("order","C")


def basis_probes(old,new,strides,offset,order):
    if not prod(old):
        return [0]*len(new),[]
    result=[]
    probes=[]
    for axis,(d,p) in enumerate(zip(new,periods(new,order),strict=True)):
        if d<=1:
            result.append(0)
            continue
        a=address(p,old,strides,offset,order)
        probes.append({"axis":axis,"flat":p,"source_coordinate":coordinates(p,old,order),"address":a})
        result.append(a-offset)
    return result,probes


def synthesize(spec,params):
    old,new,strides,offset,order=concrete(spec,params)
    size=prod(old)
    if prod(new)!=size:
        return {"status":"refuted","reason":"element count differs","witness":{
            "parameters":params,"source_elements":size,"target_elements":prod(new)}}
    candidate,probes=basis_probes(old,new,strides,offset,order)
    a=coefficients(old,strides,order)
    b=coefficients(new,candidate,order)
    differences=[p for p in a.keys()|b.keys() if a.get(p,0)!=b.get(p,0)]
    if differences:
        p=min(differences)
        witness={"parameters":params,"forced_strides":candidate,"unit_probes":probes,"flat":p,
                 "source_coordinate":coordinates(p,old,order),"target_coordinate":coordinates(p,new,order),
                 "source_address":address(p,old,strides,offset,order),
                 "forced_target_address":address(p,new,candidate,offset,order)}
        return {"status":"refuted","reason":"no affine target strides","witness":witness}
    return {"status":"proved","strides":candidate,"offset":offset,"elements":size,
            "floor_coefficients":[[k,a[k]] for k in sorted(a)]}


def replay_reshape(spec,w):
    # Necessity uses unit-coordinate probes; this check never calls the sparse
    # coefficient map or the symbolic boundary test.
    old,new,strides,offset,order=concrete(spec,w["parameters"])
    size=prod(old)
    if "source_elements" in w:
        return size!=prod(new) and w["source_elements"]==size and w["target_elements"]==prod(new)
    if size!=prod(new) or not size: return False
    forced,probes=basis_probes(old,new,strides,offset,order)
    p=w["flat"]
    if type(p) is not int or not 0<=p<size: return False
    return (forced==w["forced_strides"] and probes==w["unit_probes"] and
            coordinates(p,old,order)==w["source_coordinate"] and coordinates(p,new,order)==w["target_coordinate"] and
            address(p,old,strides,offset,order)==w["source_address"] and
            address(p,new,forced,offset,order)==w["forced_target_address"] and
            w["source_address"]!=w["forced_target_address"])


def verify_reshape(spec,timeout_ms=3000):
    schema(spec)
    run=Investigation(spec.get("parameters",{}),timeout_ms,spec.get("where",[]))
    src=spec["source"]
    order=spec.get("order","C")
    old=[expression(d,run.env) for d in src["shape"]]
    target=[expression(d,run.env) for d in spec["target_shape"]]
    strides=[expression(v,run.env) for v in src["strides"]] if "strides" in src else periods(old,"C")
    expression(src.get("offset",0),run.env)
    v=run.validate([("negative reshape extent",d>=0) for d in (*old,*target)])
    if v is not None: return v
    def refuted(m):
        params=run.witness(m)["parameters"]
        concrete_result=synthesize(spec,params)
        if concrete_result["status"]!="refuted" or not replay_reshape(spec,concrete_result["witness"]):
            raise RuntimeError("Reshape query disagrees with concrete evidence")
        return run.result("refuted",concrete_result["reason"],concrete_result["witness"])
    total=product(old)
    m=run.search("reshape_volume",total!=product(target))
    if isinstance(m,Result): return m
    if m is not None: return refuted(m)
    terms=[]
    for d,w,p in zip(old,strides,periods(old,order),strict=True):
        terms.extend([(p,w),(p*d,-d*w)])
    targets=list(zip(target,periods(target,order),strict=True))
    missing=[]
    # Query each distinct syntactic source period. Symbolically coincident
    # periods (especially singleton axes) contribute to the same coefficient.
    checked=set()
    for raw,_ in terms:
        p=z3.simplify(z3.IntVal(raw) if type(raw) is int else raw)
        if p.sexpr() in checked: continue
        checked.add(p.sexpr())
        coefficient=sum(z3.If(q==p,v,0) for q,v in terms)
        missing.append(z3.And(p>0,p<total,coefficient!=0,
                              *(z3.Or(d<=1,p!=q) for d,q in targets)))
    m=run.search("reshape_boundaries",z3.simplify(z3.Or(*missing)))
    if isinstance(m,Result): return m
    if m is not None: return refuted(m)
    return run.result("proved","a strided target view exists at every parameter assignment")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("--at",type=json.loads,default={})
    a=p.parse_args()
    print(json.dumps(synthesize(json.loads(a.spec.read_text()),a.at),indent=2))
