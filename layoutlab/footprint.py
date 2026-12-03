"""Properties of contiguous byte intervals accessed by predicated views."""
from dataclasses import dataclass

import z3

from .layout import compile_layout, expression, fields
from .verify import Investigation, Result, coordinates, number, access


@dataclass
class ByteAccess:
    view: object
    scale: object
    width: object
    origin: object

    def interval(self,coords):
        live,element=self.view.index(coords)
        start=self.origin+element*self.scale
        return live,start,start+self.width


def compile_access(spec,env,side):
    fields(spec,["view","element_bytes"],["access_bytes","origin_bytes"])
    view=compile_layout(spec["view"],env)
    scale=expression(spec["element_bytes"],env)
    width=expression(spec.get("access_bytes",spec["element_bytes"]),env)
    origin=expression(spec.get("origin_bytes",0),env)
    obligations=[(f"{side}: {msg}",c) for msg,c in view.requirements]
    obligations.extend([(f"{side}: element_bytes > 0",scale>0),(f"{side}: access_bytes > 0",width>0)])
    return ByteAccess(view,scale,width,origin),obligations


def byte_witness(model,view,coords):
    item=access(model,view.view,coords)
    _,lo,hi=view.interval(coords)
    item["bytes"]=[number(model,lo),number(model,hi)]
    return item


def verify_footprint(spec,timeout_ms):
    action=spec["check"]
    multi=action=="byte_disjoint"
    required=["left","right"] if multi else ["access"]
    required+= {"byte_bounds":["capacity_bytes"],"byte_aligned":["alignment"]}.get(action,[])
    optional=["parameters","where"]
    if action=="byte_aligned": optional.append("base_residue")
    fields(spec,["check",*required],optional)
    run=Investigation(spec.get("parameters",{}),timeout_ms,spec.get("where",[]))
    left,conditions=compile_access(spec["left" if multi else "access"],run.env,"left" if multi else "access")
    xs,box=coordinates("index",left.view.shape)
    live,start,end=left.interval(xs)
    inside=z3.And(box,live)
    if multi or action=="byte_unique":
        if multi:
            right,other=compile_access(spec["right"],run.env,"right")
            conditions.extend(other)
        else:
            right=left
        ys,second_box=coordinates("second_index",right.view.shape)
        second_live,lo,hi=right.interval(ys)
        distinct=(z3.BoolVal(True) if multi else z3.Or(*(x!=y for x,y in zip(xs,ys,strict=True))))
        violation=z3.And(inside,second_box,second_live,distinct,left.view.storage==right.view.storage,
                         start<hi,lo<end)
        reason="live byte intervals intersect"
    elif action=="byte_bounds":
        capacity=expression(spec["capacity_bytes"],run.env)
        conditions.append(("capacity_bytes >= 0",capacity>=0))
        violation=z3.And(inside,z3.Or(start<0,end>capacity))
        reason="byte interval outside allocation"
    else:
        alignment=expression(spec["alignment"],run.env)
        residue=expression(spec.get("base_residue",0),run.env)
        conditions.extend([("alignment > 0",alignment>0),
                           ("base_residue in range",z3.And(0<=residue,residue<alignment))])
        violation=z3.And(inside,(residue+start)%alignment!=0)
        reason="misaligned byte access"
    validation=run.validate(conditions)
    if validation is not None: return validation
    m=run.search(action,violation)
    if isinstance(m,Result): return m
    if m is None: return run.result("proved",action)
    witness=dict(run.witness(m),first=byte_witness(m,left,xs))
    if multi or action=="byte_unique":
        witness["second"]=byte_witness(m,right,ys)
        a,b=witness["first"]["bytes"],witness["second"]["bytes"]
        witness["intersection"]=[max(a[0],b[0]),min(a[1],b[1])]
    elif action=="byte_bounds":
        witness["capacity_bytes"]=number(m,capacity)
    else:
        witness["alignment"]=number(m,alignment)
        witness["base_residue"]=number(m,residue)
        witness["remainder"]=number(m,(start+residue)%alignment)
    return run.result("refuted",reason,witness)
