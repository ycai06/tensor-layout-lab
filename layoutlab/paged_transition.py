"""Verify a copy epoch followed by a paged append, for arbitrary initial cache contents."""
from collections import defaultdict
from copy import deepcopy
from dataclasses import dataclass

from .oracle import check_domain
from .paged_intervals import inspect
from .paged_oracle import concrete


def clipped(begin,end,base,size):
    lo,hi=max(0,begin-base),min(size,end-base)
    return (lo,hi) if lo<hi else None


def overlaps(left,right):
    return left is not None and right is not None and max(left[0],right[0])<min(left[1],right[1])


@dataclass(frozen=True)
class Reference:
    request:int
    page:int
    source:int
    base:int
    retained:tuple|None
    append:tuple|None

    @property
    def key(self):
        return self.request,self.page


def snapshot(spec,params,fresh):
    check_domain(spec,params)
    pool,rows=concrete(spec,params)
    if pool["layout"] not in ("NHD","HND") or pool["storage"] not in ("combined","separate"):
        raise ValueError("unknown cache layout")
    size=pool["page_size"]
    refs=[]
    for r,row in enumerate(rows):
        n,first=row["length"],row["first"]
        count=(first+n+size-1)//size if n else 0
        if count>len(row["pages"]): raise ValueError("missing live source page")
        for p,source in enumerate(row["pages"][:count]):
            if not 0<=source<pool["frames"]: raise ValueError("live source frame outside pool")
            base=p*size-first
            keep=n-row["append"]
            refs.append(Reference(r,p,source,base,clipped(0,keep,base,size),clipped(keep,n,base,size)))
    if not isinstance(fresh,(list,tuple)) or any(type(f) is not int or not 0<=f<pool["frames"] for f in fresh):
        raise ValueError("lease contains an invalid physical frame")
    if len(set(fresh))!=len(fresh) or set(fresh)&{x.source for x in refs}:
        raise ValueError("fresh leases must be distinct and disjoint from live sources")
    return pool,refs


def incompatible(a,b):
    # Retaining the same lane from two different old frames generally requires
    # two distinct values, even when neither logical token will be appended.
    return (overlaps(a.append,b.append) or overlaps(a.append,b.retained) or
            overlaps(a.retained,b.append) or (a.source!=b.source and overlaps(a.retained,b.retained)))


def merge_intervals(spans):
    merged=[]
    for lo,hi in sorted(spans):
        if merged and lo<=merged[-1][1]:
            merged[-1]=(merged[-1][0],max(hi,merged[-1][1]))
        else: merged.append((lo,hi))
    return merged


def materialize(refs, destinations):
    """Create a single write per demanded retained lane on each fresh frame."""
    remap=[]
    demand=defaultdict(list)
    for ref,dest in zip(refs,destinations,strict=True):
        if dest==ref.source: continue
        remap.append([ref.request,ref.page,dest])
        if ref.retained is not None: demand[ref.source,dest].append(ref.retained)
    copies=[[source,dest,lo,hi] for (source,dest),spans in sorted(demand.items())
            for lo,hi in merge_intervals(spans)]
    return {"remap":remap,"copies":copies}


def malformed_rows(rows,n):
    return not isinstance(rows,list) or any(not isinstance(x,(list,tuple)) or len(x)!=n or
                                              any(type(v) is not int for v in x) for x in rows)


def verify_transition(spec,params,fresh,plan):
    pool,refs=snapshot(spec,params,fresh)
    if not isinstance(plan,dict) or set(plan)!={"remap","copies"} or malformed_rows(plan["remap"],3) or malformed_rows(plan["copies"],4):
        raise ValueError("expected remap triples and copy quadruples")
    by_key={ref.key:ref for ref in refs}
    targets={}
    def fail(reason,**witness): return {"status":"refuted","reason":reason,"witness":witness}
    for r,p,dest in plan["remap"]:
        key=(r,p)
        if key not in by_key or key in targets or dest not in fresh:
            return fail("invalid remap",request=r,page=p,destination=dest)
        targets[key]=dest
    incoming=defaultdict(list)
    sources={ref.source for ref in refs}
    for i,(source,dest,lo,hi) in enumerate(plan["copies"]):
        if source not in sources or dest not in fresh or not 0<=lo<hi<=pool["page_size"]:
            return fail("invalid copy",copy=i,source=source,destination=dest,lanes=[lo,hi])
        incoming[dest].append((lo,hi,source,i))
    for dest,spans in incoming.items():
        spans.sort()
        for left,right in zip(spans,spans[1:]):
            if right[0]<left[1]:
                return fail("overlapping copy writes",destination=dest,lane=right[0],copies=[left[3],right[3]])
    for ref in refs:
        if ref.key not in targets or ref.retained is None: continue
        dest=targets[ref.key]
        cursor,end=ref.retained
        for lo,hi,source,_ in incoming[dest]:
            if hi<=cursor: continue
            if cursor>=end or lo>cursor: break
            if source!=ref.source: break
            cursor=min(end,hi)
        if cursor<end:
            origin=next((source for lo,hi,source,_ in incoming[dest] if lo<=cursor<hi),dest)
            return fail("retained token changed",request=ref.request,token=ref.base+cursor,
                        destination=dest,lane=cursor,expected_origin=ref.source,observed_origin=origin)
    post=deepcopy(spec)
    for (r,p),dest in targets.items(): post["requests"][r]["pages"][p]=dest
    owned=inspect(post,params)
    if owned["status"]!="proved":
        return fail("post-append ownership conflict",access=owned["witness"])
    return {"status":"proved","fresh_used":len(set(targets.values())|set(incoming)),
            "copied_token_slots":sum(hi-lo for _,_,lo,hi in plan["copies"]),
            "remapped_references":len(targets)}
