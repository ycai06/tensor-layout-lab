"""Exact ownership of a target read by zero or more same-domain layouts."""
import z3

from .layout import compile_layout,fields,SpecError
from .verify import Investigation,Result,access,coordinates,number


def ownership_reason(target,pieces):
    owners=[p for p in pieces if p is not None]
    if target is None and owners: return "read outside target mask"
    if target is not None and not owners: return "target read has no owner"
    if len(owners)>1: return "target read has multiple owners"
    if owners and target!=owners[0]: return "owner reads a different element"
    return None


def verify_partition(spec,timeout_ms):
    fields(spec,["check","target","pieces"],["parameters","where"])
    if not isinstance(spec["pieces"],list): raise SpecError("pieces must be an array of layouts")
    run=Investigation(spec.get("parameters",{}),timeout_ms,spec.get("where",[]))
    target=compile_layout(spec["target"],run.env)
    parts=[compile_layout(v,run.env) for v in spec["pieces"]]
    conditions=[(f"target: {m}",c) for m,c in target.requirements]
    for i,view in enumerate(parts):
        conditions.extend((f"piece {i}: {m}",c) for m,c in view.requirements)
    validation=run.validate(conditions)
    if validation is not None: return validation
    def shape_diff(part):
        if len(part.shape)!=len(target.shape): return z3.BoolVal(True)
        return z3.Or(*(a!=b for a,b in zip(part.shape,target.shape,strict=True)))
    m=run.search("partition_shape",z3.Or(*(shape_diff(p) for p in parts)))
    if isinstance(m,Result): return m
    if m is not None:
        i=next(i for i,p in enumerate(parts) if z3.is_true(m.eval(shape_diff(p),model_completion=True)))
        return run.result("refuted","piece shape mismatch",dict(run.witness(m),piece=i,
                          target_shape=[number(m,d) for d in target.shape],
                          piece_shape=[number(m,d) for d in parts[i].shape]))
    xs,box=coordinates("index",target.shape)
    live,address=target.index(xs)
    reads=[p.index(xs) for p in parts]
    count=sum(z3.If(p_live,1,0) for p_live,_ in reads)
    wrong=z3.Or(*(z3.And(live,p_live,z3.Or(p.storage!=target.storage,addr!=address))
                  for p,(p_live,addr) in zip(parts,reads,strict=True)))
    m=run.search("partition",z3.And(box,z3.Or(count!=z3.If(live,1,0),wrong)))
    if isinstance(m,Result): return m
    if m is None: return run.result("proved","partition")
    t=access(m,target,xs)
    p=[access(m,view,xs)["read"] for view in parts]
    return run.result("refuted",ownership_reason(t["read"],p),
                      dict(run.witness(m),index=t["index"],target=t["read"],pieces=p))
