"""Concrete paged KV semantics using tensor coordinates and row-major storage offsets."""
from .oracle import expr


def concrete(spec,params):
    desc=spec["pool"]
    pool={k:expr(desc[k],params) for k in ("frames","page_size","heads","dim")}
    pool.update(layout=desc["layout"],storage=desc["storage"])
    if pool["frames"]<0 or min(pool[k] for k in ("page_size","heads","dim"))<=0:
        raise ValueError("invalid pool extent")
    requests=[]
    for row in spec["requests"]:
        length,append,first=(expr(row.get(k,0),params) for k in ("length","append","first"))
        if not 0<=append<=length or not 0<=first<pool["page_size"]: raise ValueError("invalid request")
        requests.append(dict(length=length,append=append,first=first,pages=[expr(x,params) for x in row["pages"]]))
    return pool,requests


def scalar(pool,frame,lane,kv,head,channel):
    # Construct the tuple the actual tensor indexes; Horner-flatten its axes.
    size,heads,dim=pool["page_size"],pool["heads"],pool["dim"]
    terms=[(frame,pool["frames"])]
    storage="KV" if pool["storage"]=="combined" else ("K","V")[kv]
    if storage=="KV": terms.append((kv,2))
    terms.extend([(lane,size),(head,heads)] if pool["layout"]=="NHD" else [(head,heads),(lane,size)])
    terms.append((channel,dim))
    offset=0
    for x,n in terms:
        if not 0<=x<n: raise ValueError("scalar index outside paged storage")
        offset=offset*n+x
    return storage,offset


def observe(pool,requests,r,t):
    if type(r) is not int or not 0<=r<len(requests): raise ValueError("invalid request index")
    row=requests[r]
    if type(t) is not int or not 0<=t<row["length"]: raise ValueError("token outside live request")
    p,lane=divmod(t+row["first"],pool["page_size"])
    frame=row["pages"][p] if p<len(row["pages"]) else None
    key=None if frame is None or not 0<=frame<pool["frames"] else scalar(pool,frame,lane,0,0,0)[1]
    return dict(request=r,token=t,role="retained" if t<row["length"]-row["append"] else "append",
                logical_page=p,page_offset=lane,frame=frame,key_element=key)


def replay_paged(spec,witness):
    pool,rows=concrete(spec,witness["parameters"])
    a=witness["first"]
    if observe(pool,rows,a["request"],a["token"])!=a: return False
    if a["key_element"] is None: return "second" not in witness
    b=witness["second"]
    return (observe(pool,rows,b["request"],b["token"])==b and a["role"]=="append" and
            (a["request"],a["token"])!=(b["request"],b["token"]) and a["key_element"]==b["key_element"])


def reference(spec,params):
    """Enumerate all K/V scalar cells of every live token on small inputs."""
    pool,rows=concrete(spec,params)
    occupied={}
    for r,row in enumerate(rows):
        for t in range(row["length"]):
            token=observe(pool,rows,r,t)
            if token["key_element"] is None: return False
            write=token["role"]=="append"
            for kv in range(2):
                for h in range(pool["heads"]):
                    for d in range(pool["dim"]):
                        cell=scalar(pool,token["frame"],token["page_offset"],kv,h,d)
                        if cell in occupied and (write or occupied[cell]): return False
                        occupied[cell]=write
    return True
