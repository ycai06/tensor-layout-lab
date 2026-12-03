"""Independent byte-interval checks by enumeration, sorting and concrete replay."""
from .oracle import expr,enumerate_view,replay_view,check_domain


def properties(desc,params):
    size=expr(desc["element_bytes"],params)
    width=expr(desc.get("access_bytes",desc["element_bytes"]),params)
    origin=expr(desc.get("origin_bytes",0),params)
    if min(size,width)<=0: raise ValueError("Access size must be positive")
    return size,width,origin


def interval(props,read):
    scale,width,origin=props
    storage,element=read
    start=origin+element*scale
    return storage,start,start+width


def intervals(desc,params):
    table=enumerate_view(desc["view"],params)
    props=properties(desc,params)
    return sorted(interval(props,read) for read in table.cells.values())


def check_footprint(spec,params):
    check_domain(spec,params)
    action=spec["check"]
    entries=intervals(spec["left" if action=="byte_disjoint" else "access"],params)
    if action=="byte_bounds":
        cap=expr(spec["capacity_bytes"],params)
        if cap<0: raise ValueError("Invalid allocation")
        return all(0<=lo and hi<=cap for _,lo,hi in entries)
    if action=="byte_aligned":
        align,res=expr(spec["alignment"],params),expr(spec.get("base_residue",0),params)
        if not 0<=res<align: raise ValueError("Invalid alignment or residue")
        return all((lo+res)%align==0 for _,lo,_ in entries)
    if action=="byte_unique":
        # All records from one view have equal width and storage. Consecutive
        # intervals in start order expose any overlap, including duplicates.
        return all(hi<=next_lo for (_,_,hi),(_,next_lo,_) in zip(entries,entries[1:]))
    other=intervals(spec["right"],params)
    i=j=0
    while i<len(entries) and j<len(other):
        a,lo,hi=entries[i]
        b,lo2,hi2=other[j]
        if a<b or (a==b and hi<=lo2): i+=1
        elif b<a or hi2<=lo: j+=1
        else: return False
    return True


def replay_footprint(spec,w):
    params=w["parameters"]
    check_domain(spec,params)
    action=spec["check"]
    def read(desc,item):
        view=replay_view(desc["view"],params)
        idx=item["index"]
        if len(idx)!=len(view.shape) or any(type(i) is not int or not 0<=i<n for i,n in zip(idx,view.shape)):
            raise ValueError("Witness coordinate outside logical box")
        value=view.read(idx)
        if value is None or item["read"]!={"storage":value[0],"element":value[1]}:
            raise ValueError("Witness does not match a live element")
        storage,lo,hi=interval(properties(desc,params),value)
        if item["bytes"]!=[lo,hi]: raise ValueError("Incorrect byte footprint")
        return storage,lo,hi

    desc=spec["left" if action=="byte_disjoint" else "access"]
    storage,lo,hi=read(desc,w["first"])
    if action=="byte_bounds":
        cap=expr(spec["capacity_bytes"],params)
        return w["capacity_bytes"]==cap and (lo<0 or hi>cap)
    if action=="byte_aligned":
        align=expr(spec["alignment"],params)
        base=expr(spec.get("base_residue",0),params)
        rem=(base+lo)%align
        return (w["alignment"],w["base_residue"],w["remainder"])==(align,base,rem) and rem!=0
    other,lo2,hi2=read(spec.get("right",desc),w["second"])
    low,high=max(lo,lo2),min(hi,hi2)
    return (storage==other and low<high and w["intersection"]==[low,high]
            and (action=="byte_disjoint" or w["first"]["index"]!=w["second"]["index"]))
