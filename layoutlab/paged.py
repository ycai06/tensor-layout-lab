"""Symbolic ownership for a batch of complete-token writes into a paged KV cache."""
from dataclasses import dataclass
import z3
from .layout import expression, fields, SpecError
from .verify import Investigation, number, Result


@dataclass
class Request:
    length: object
    append: object
    first: object
    pages: list


def select(index, choices, default):
    result = default
    for i in reversed(range(len(choices))):
        result = z3.If(index==i,choices[i],result)
    return result


@dataclass
class Access:
    request: object
    token: object
    live: object
    write: object
    page: object
    lane: object
    present: object
    frame: object


def logical_access(name, requests, page_size):
    r,t = z3.Ints(f"{name}_request {name}_token")
    zero = z3.IntVal(0)
    length = select(r,[x.length for x in requests],zero)
    append = select(r,[x.append for x in requests],zero)
    first = select(r,[x.first for x in requests],zero)
    physical = t + first
    page,lane = physical/page_size, physical%page_size
    frames = [select(page,x.pages,z3.IntVal(-1)) for x in requests]
    frame = select(r,frames,z3.IntVal(-1))
    page_count = select(r,[z3.IntVal(len(x.pages)) for x in requests],zero)
    return Access(r,t,z3.And(r>=0,r<len(requests),t>=0,t<length),t>=length-append,
                  page,lane,z3.And(page>=0,page<page_count),frame)


def reason(first,second=None):
    if first["frame"] is None: return "missing live page entry"
    if first["key_element"] is None: return "live frame outside allocation"
    if second is None: raise ValueError("missing second ownership witness")
    return "two appends share a slot" if second["role"]=="append" else "append overlaps retained token"


def verify_paged(spec, timeout_ms):
    fields(spec,["check","pool","requests"],["parameters","where","encoding"])
    encoding=spec.get("encoding","token")
    if encoding not in ("token","interval"): raise SpecError("expected token or interval encoding")
    pool=spec["pool"]
    fields(pool,["frames","page_size","heads","dim","layout","storage"])
    if pool["layout"] not in ("NHD","HND") or pool["storage"] not in ("separate","combined"):
        raise SpecError("invalid paged cache layout or storage")
    if not isinstance(spec["requests"],list): raise SpecError("requests must be an array")
    run=Investigation(spec.get("parameters",{}),timeout_ms,spec.get("where",[]))
    def term(x): return expression(x,run.env)
    frames,size,heads,dim=(term(pool[k]) for k in ("frames","page_size","heads","dim"))
    conditions=[("invalid pool dimensions",z3.And(frames>=0,size>0,heads>0,dim>0))]
    requests=[]
    for i,item in enumerate(spec["requests"]):
        fields(item,["length","append","pages"],["first"])
        if not isinstance(item["pages"],list): raise SpecError("pages must be an array")
        request=Request(term(item["length"]),term(item["append"]),term(item.get("first",0)),
                        [term(v) for v in item["pages"]])
        conditions.append((f"request {i} has invalid retained or appended span",
                           z3.And(request.first>=0,request.first<size,request.append>=0,
                                  request.append<=request.length)))
        requests.append(request)
    valid=run.validate(conditions)
    if valid is not None: return valid
    if encoding=="interval":
        from .paged_symbolic_intervals import check_intervals
        return check_intervals(run,spec,requests,frames,size)
    a=logical_access("first",requests,size)
    def record(m,x):
        present=z3.is_true(m.eval(x.present,model_completion=True))
        frame=number(m,x.frame) if present else None
        p,off=number(m,x.page),number(m,x.lane)
        read=None
        if frame is not None and 0<=frame<number(m,frames):
            # Key, head zero, channel zero. Every token covers all K and V
            # heads/channels, so one representative scalar witnesses overlap.
            page_words=number(m,size*heads*dim)
            pitch=number(m,heads*dim if pool["layout"]=="NHD" else dim)
            read=frame*page_words*(2 if pool["storage"]=="combined" else 1)+off*pitch
        return dict(request=number(m,x.request),token=number(m,x.token),
                    role="append" if z3.is_true(m.eval(x.write,model_completion=True)) else "retained",
                    logical_page=p,page_offset=off,frame=frame,key_element=read)
    bad=z3.And(a.live,z3.Or(z3.Not(a.present),a.frame<0,a.frame>=frames))
    m=run.search("paged_bounds",bad)
    if isinstance(m,Result): return m
    if m is not None:
        first=record(m,a)
        return run.result("refuted",reason(first),dict(run.witness(m),first=first))
    b=logical_access("second",requests,size)
    overlap=z3.And(a.live,b.live,a.write,z3.Or(a.request!=b.request,a.token!=b.token),
                   a.frame==b.frame,a.lane==b.lane)
    m=run.search("paged_write_ownership",overlap)
    if isinstance(m,Result): return m
    if m is None: return run.result("proved","all live pages valid and append slots exclusively owned")
    first,second=record(m,a),record(m,b)
    return run.result("refuted",reason(first,second),dict(run.witness(m),first=first,second=second))
