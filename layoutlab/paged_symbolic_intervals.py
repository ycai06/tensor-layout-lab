"""Division-free SMT formulation of whole-token ownership using clipped logical page intervals."""
from dataclasses import dataclass
from itertools import combinations
import z3
from .verify import Result,number


@dataclass
class Span:
    request:int
    page:int
    write:bool
    frame:object
    start:object
    stop:object


def maximum(a,b): return z3.If(a>=b,a,b)
def minimum(a,b): return z3.If(a<=b,a,b)


def check_intervals(run,spec,requests,frames,size):
    from .paged import reason
    from .paged_oracle import concrete,observe
    spans=[]
    bounds=[]
    for i,row in enumerate(requests):
        available=size*len(row.pages)-row.first
        missing=z3.And(row.length>0,row.length>available)
        bounds.append((missing,(i,maximum(0,available))))
        retained=row.length-row.append
        for page,frame in enumerate(row.pages):
            logical_base=page*size-row.first
            for begin,end,write in [(0,retained,False),(retained,row.length,True)]:
                lo=maximum(0,begin-logical_base)
                hi=minimum(size,end-logical_base)
                spans.append(Span(i,page,write,frame,lo,hi))
                condition=z3.And(lo<hi,z3.Or(frame<0,frame>=frames))
                bounds.append((condition,(i,logical_base+lo)))
    def search(name,candidates):
        model=run.search(name,z3.Or(*(condition for condition,_ in candidates)))
        if model is None or isinstance(model,Result): return model
        for condition,metadata in candidates:
            if z3.is_true(model.eval(condition,model_completion=True)):
                return model,metadata
        raise ArithmeticError("SAT disjunction without a satisfied alternative")
    def report(model,pair):
        params=run.witness(model)
        pool,rows=concrete(spec,params["parameters"])
        tokens=[observe(pool,rows,i,number(model,t)) for i,t in pair]
        evidence=dict(params,first=tokens[0])
        if len(tokens)==2: evidence["second"]=tokens[1]
        return run.result("refuted",reason(*tokens),evidence)
    outcome=search("interval_page_bounds",bounds)
    if isinstance(outcome,Result): return outcome
    if outcome is not None:
        model,token=outcome
        return report(model,[token])
    overlaps=[]
    for a,b in combinations(spans,2):
        if not a.write and not b.write: continue
        if a.request==b.request and a.page==b.page: continue
        first,second=(a,b) if a.write else (b,a)
        lane=maximum(first.start,second.start)
        condition=z3.And(first.frame==second.frame,lane<minimum(first.stop,second.stop))
        tokens=[(x.request,x.page*size+lane-requests[x.request].first) for x in (first,second)]
        overlaps.append((condition,tokens))
    outcome=search("interval_write_ownership",overlaps)
    if isinstance(outcome,Result): return outcome
    if outcome is not None: return report(*outcome)
    return run.result("proved","all live pages valid and append slots exclusively owned")
