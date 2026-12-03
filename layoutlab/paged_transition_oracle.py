"""Small CPU reference for copy-on-write. Simulate scalar payload provenance explicitly."""
from itertools import product
from .oracle import check_domain,OracleLimit
from .paged_oracle import concrete,scalar


def tokens_at(pool,rows):
    size=pool["page_size"]
    tokens=[]
    for r,row in enumerate(rows):
        for t in range(row["length"]):
            j,l=divmod(row["first"]+t,size)
            frame=row["pages"][j]
            if not 0<=frame<pool["frames"]: raise ValueError("invalid live source")
            tokens.append((r,t,j,l,frame,t>=row["length"]-row["append"]))
    return tokens


def reference_transition(spec,params,fresh,plan):
    check_domain(spec,params)
    pool,rows=concrete(spec,params)
    if (sum(r["length"] for r in rows)+sum(hi-lo for _,_,lo,hi in plan["copies"]))*pool["heads"]*pool["dim"]*2>2_000_000:
        raise OracleLimit("scalar transition oracle budget")
    tokens=tokens_at(pool,rows)
    available={(r,j) for r,_,j,_,_,_ in tokens}
    sources={src for _,_,_,_,src,_ in tokens}
    if len(fresh)!=len(set(fresh)) or sources.intersection(fresh) or any(not 0<=f<pool["frames"] for f in fresh):
        raise ValueError("invalid fresh lease")
    target={}
    for r,j,dest in plan["remap"]:
        if (r,j) not in available or (r,j) in target or dest not in fresh: return False
        target[r,j]=dest
    def cells(frame,lane):
        for kv,h,d in product(range(2),range(pool["heads"]),range(pool["dim"])):
            yield scalar(pool,frame,lane,kv,h,d)
    # Unwritten scalar cells initially hold their own distinct identifiers.
    # Duplicated copy writes are invalid even when the copied values agree.
    memory={}
    for source,dest,lo,hi in plan["copies"]:
        if source not in sources or dest not in fresh or not 0<=lo<hi<=pool["page_size"]: return False
        for lane in range(lo,hi):
            for dst,src in zip(cells(dest,lane),cells(source,lane),strict=True):
                if dst in memory: return False
                memory[dst]=("initial",src)
    for r,t,j,lane,source,write in tokens:
        if write:
            dest=target.get((r,j),source)
            for k,cell in enumerate(cells(dest,lane)):
                memory[cell]=("new",r,t,k)
    for r,t,j,lane,source,write in tokens:
        dest=target.get((r,j),source)
        for k,(old,after) in enumerate(zip(cells(source,lane),cells(dest,lane),strict=True)):
            expected=("new",r,t,k) if write else ("initial",old)
            if memory.get(after,("initial",after))!=expected: return False
    return True


def exhaustive_cost(spec,params,leased,limit=50000):
    pool,rows=concrete(spec,params)
    tokens=tokens_at(pool,rows)
    sources={(r,j):f for r,_,j,_,f,_ in tokens}
    keys=sorted(sources)
    if (1+len(leased))**len(keys)>limit: raise OracleLimit("placement enumeration budget")
    best=None
    tried=0
    for dests in product(*[(sources[k],*leased) for k in keys]):
        targets=dict(zip(keys,dests,strict=True))
        demanded={}
        copied=set()
        tried+=1
        for r,t,j,l,f,write in tokens:
            dest=targets[r,j]
            tag=("append",r,t) if write else ("initial",f,l)
            if demanded.setdefault((dest,l),tag)!=tag: break
            if dest!=f and not write: copied.add((dest,l))
        else:
            costs=(len(set(dests)&set(leased)),len(copied),sum(d!=sources[k] for k,d in targets.items()))
            if best is None or costs<best: best=costs
    return best,tried
