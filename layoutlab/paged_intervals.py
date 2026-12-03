"""Concrete page-interval ownership check. Work scales with referenced pages."""
from collections import defaultdict
from dataclasses import dataclass
from .oracle import check_domain
from .paged_oracle import concrete,observe


@dataclass(frozen=True)
class Segment:
    lo: int
    hi: int
    request: int
    token_base: int   # logical token at physical lane zero
    write: bool


def inspect(spec,params):
    check_domain(spec,params)
    try: pool,rows=concrete(spec,params)
    except ValueError as e: return {"status":"invalid","reason":str(e),"parameters":params}
    size=pool["page_size"]
    segments=defaultdict(list)
    def bad(r,t):
        token=observe(pool,rows,r,t)
        return {"status":"refuted","witness":{"parameters":params,"first":token}}
    for r,row in enumerate(rows):
        first,length,append=row["first"],row["length"],row["append"]
        if length and first+length>size*len(row["pages"]):
            return bad(r,max(0,size*len(row["pages"])-first))
        for start,end,write in [(0,length-append,False),(length-append,length,True)]:
            if start==end: continue
            for page in range((first+start)//size,(first+end-1)//size+1):
                base=page*size-first
                lo,hi=max(0,start-base),min(size,end-base)
                frame=row["pages"][page]
                if not 0<=frame<pool["frames"]: return bad(r,base+lo)
                segments[frame].append(Segment(lo,hi,r,base,write))
    for spans in segments.values():
        # Among earlier intervals, maximum end is sufficient to decide
        # whether any intersects the next start. Keep one per access mode.
        longest=[None,None]
        for span in sorted(spans,key=lambda x:x.lo):
            prior=(longest if span.write else longest[1:])
            for old in prior:
                if old is None or old.hi<=span.lo: continue
                a,b=(span,old) if span.write else (old,span)
                return {"status":"refuted","witness":{
                    "parameters":params,"first":observe(pool,rows,a.request,a.token_base+span.lo),
                    "second":observe(pool,rows,b.request,b.token_base+span.lo)}}
            r=int(span.write)
            if longest[r] is None or longest[r].hi<span.hi: longest[r]=span
    return {"status":"proved","parameters":params,"live_page_segments":sum(map(len,segments.values()))}
