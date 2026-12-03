"""Execute certified copy-then-append plans and check every retained and appended vector."""
import argparse
from collections import Counter
from copy import deepcopy
from itertools import accumulate,product
import json
from pathlib import Path

from layoutlab.paged_transition import verify_transition
from research.paged_device import append_kernel,enqueue


def run_case(torch,kernel,case,result,layout,storage):
    spec=deepcopy(case["snapshot"])
    spec["pool"].update(layout=layout,storage=storage,dim=64)
    params,fresh,plan=case["parameters"],case["fresh"],result["plan"]
    assert not params
    assert verify_transition(spec,params,fresh,plan)["status"]=="proved"
    pool,rows=spec["pool"],spec["requests"]
    P,H,D,F=(pool[x] for x in ("page_size","heads","dim","frames"))
    shape=(P,H,D) if layout=="NHD" else (H,P,D)
    words=F*P*H*D
    guard=16
    base=[];dev=[]
    for count in ([2*words] if storage=="combined" else [words,words]):
        start=-1-1_000_000*len(base)
        values=start-torch.arange(count+2*guard,dtype=torch.float32)
        base.append(values);dev.append(values.to("cuda"))
    def views(buffers):
        if storage=="combined": return buffers[0][guard:-guard].reshape(F,2,*shape).unbind(1)
        return [b[guard:-guard].reshape(F,*shape) for b in buffers]
    old=views(base);cache=views(dev)
    expected=[b.clone() for b in base];expected_cache=views(expected)
    def lanes(t,frame,lo,hi):
        if layout=="NHD": return t[frame,lo:hi]
        return t[frame,:,lo:hi].transpose(0,1)
    for src,dst,lo,hi in plan["copies"]:
        for kv in (0,1):
            lanes(cache[kv],dst,lo,hi).copy_(lanes(cache[kv],src,lo,hi))
            lanes(expected_cache[kv],dst,lo,hi).copy_(lanes(old[kv],src,lo,hi))
    post=deepcopy(rows)
    for r,j,dst in plan["remap"]: post[r]["pages"][j]=dst
    slots=[(r,t) for r,row in enumerate(post) for t in range(row["length"]-row["append"],row["length"])][::-1]
    logical_to_batch={key:i for i,key in enumerate(slots)}
    data=torch.arange(len(slots)*H*D,dtype=torch.float32).reshape(len(slots),H,D)
    payload=[data+1,data+2_000_000]
    k,v=[x.to("cuda") for x in payload]
    ids=[f for row in post for f in row["pages"]]
    ptr=list(accumulate((len(row["pages"]) for row in post),initial=0))
    last=[(row.get("first",0)+row["length"]-1)%P+1 if row["length"] else 0 for row in post]
    arrays=[torch.tensor(a,device="cuda",dtype=torch.int32) for a in
            (ids,ptr,last,[r for r,_ in slots],[post[r].get("first",0)+t for r,t in slots])]
    enqueue(kernel,torch,cache,k,v,arrays,layout,P,len(post))
    torch.cuda.synchronize()
    actual=[x.cpu() for x in dev]
    after=views(actual)
    counts=Counter(retained=0,appended=0)
    for r,row in enumerate(post):
        for t in range(row["length"]):
            page,lane=divmod(row.get("first",0)+t,P)
            src,dst=rows[r]["pages"][page],row["pages"][page]
            batch=logical_to_batch.get((r,t))
            for kv in (0,1):
                expected_token=(lanes(old[kv],src,lane,lane+1)[0] if batch is None else payload[kv][batch])
                assert torch.equal(lanes(after[kv],dst,lane,lane+1)[0],expected_token)
                if batch is not None: lanes(expected_cache[kv],dst,lane,lane+1)[0].copy_(expected_token)
                counts["retained" if batch is None else "appended"]+=H*D
    assert all(torch.equal(a,e) for a,e in zip(actual,expected,strict=True))
    counts["full_allocation_scalars"]=sum(x.numel()-2*guard for x in dev)
    counts["guards"]=2*guard*len(dev)
    return dict(counts)


def run(nvcc,upstream,arch):
    import torch
    results=[]
    with append_kernel(nvcc,upstream,arch) as (kernel,metadata):
        for directory in sorted(Path("reports/paged-repairs").iterdir()):
            case=json.loads((directory/"spec.json").read_text())
            answer=json.loads((directory/"result.json").read_text())
            if answer["status"]!="optimal": continue
            for layout,storage in product(("NHD","HND"),("separate","combined")):
                counts=run_case(torch,kernel,case,answer,layout,storage)
                results.append(dict(case=directory.name,layout=layout,storage=storage,**counts))
    keys=("retained","appended","full_allocation_scalars","guards")
    return dict(gpu=torch.cuda.get_device_name(),**metadata,runs=results,totals={k:sum(r[k] for r in results) for k in keys})


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--nvcc",default="nvcc");p.add_argument("--source",default=".tools/flashinfer")
    p.add_argument("--arch",default="sm_120");a=p.parse_args()
    print(json.dumps(run(a.nvcc,a.source,a.arch),indent=2))
