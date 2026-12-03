"""Compare the official FlashInfer append kernel's entire output buffer to a scalar oracle."""
import argparse
import ctypes as C
from contextlib import contextmanager
from hashlib import sha256
from itertools import accumulate,product
import json
from pathlib import Path
import random
import subprocess
import tempfile

from layoutlab.paged_oracle import concrete,scalar
from layoutlab.paged_intervals import inspect
from layoutlab.paged_csr import from_csr,dispatch


PIN = "ebf047a43bf84a2d0a635d25c697b51f4addded9"


def workloads():
    # rows contain post-append length, append count and the actual CSR page IDs.
    return [
        ("published",16,32,128,[(45,45,[0,1,2]),(8,8,[3]),(25,25,[4,5]),(22,22,[6,7])]),
        ("shared-full",4,3,64,[(6,2,[5,2]),(7,3,[5,1]),(1,0,[3])]),
        ("shared-partial",7,4,128,[(6,2,[4]),(4,0,[4]),(8,1,[2,6])]),
        ("reordered",3,2,256,[(4,3,[6,2]),(8,7,[3,7,0]),(1,1,[5])]),
        ("page-size-one",1,1,64,[(3,2,[5,1,4]),(2,1,[5,2])]),
        ("mixed-lengths",16,8,256,[(12,0,[2]),(17,1,[2,0]),(34,18,[2,8,5])]),
    ]


def launch_case(function,torch,case,layout,storage,padded):
    label,size,heads,dim,rows=case
    frames=2+max(max(ids) for _,_,ids in rows)
    spec={"check":"paged_append","pool":dict(frames=frames,page_size=size,heads=heads,dim=dim,
            layout=layout,storage=storage),"requests":[dict(length=n,append=k,pages=ids) for n,k,ids in rows]}
    assert inspect(spec,{})["status"]=="proved"
    pool,_=concrete(spec,{})
    ids=[p for _,_,pages in rows for p in pages]
    indptr=list(accumulate((len(p) for _,_,p in rows),initial=0))
    last=[(n-1)%size+1 for n,_,_ in rows]
    slots=[(r,t) for r,(n,k,_) in enumerate(rows) for t in range(n-k,n)]
    random.Random(1337).shuffle(slots)
    imported=from_csr(spec["pool"],indptr,ids,last,[k for _,k,_ in rows])
    assert imported==spec
    assert dispatch(imported,[r for r,_ in slots],[t for _,t in slots])["status"]=="proved"
    nnz=len(slots)
    def i32(x): return torch.tensor(x,device="cuda",dtype=torch.int32)
    arrays=[i32(ids),i32(indptr),i32(last),i32([r for r,_ in slots]),i32([t for _,t in slots])]
    shape=(size,heads,dim) if layout=="NHD" else (heads,size,dim)
    words=frames*size*heads*dim
    guard=16
    def buffer(count):
        base=-1-torch.arange(count+2*guard,dtype=torch.float32)
        return base,base.to("cuda")
    if storage=="combined":
        expected,dev=buffer(2*words)
        caches=dev[guard:-guard].view(frames,2,*shape).unbind(1)
        backing=[(expected,dev)]
    else:
        backing=[buffer(words),buffer(words)]
        caches=[d[guard:-guard].view(frames,*shape) for _,d in backing]
    data=torch.arange(nnz*heads*dim,dtype=torch.float32).view(nnz,heads,dim)
    source=[data+1,data+2_000_000]
    def upload(s,pad):
        pitch=dim+pad
        row=heads*pitch+(4 if padded else 0)
        owner=torch.zeros(nnz*row,dtype=torch.float32,device="cuda")
        values=torch.as_strided(owner,(nnz,heads,dim),(row,pitch,1)); values.copy_(s)
        return values
    key,value=[upload(s,(4+i*4) if padded else 0) for i,s in enumerate(source)]
    enqueue(function,torch,caches,key,value,arrays,layout,size,len(rows))
    torch.cuda.synchronize()
    for i,(r,t) in enumerate(slots):
        page,lane=divmod(t,size)
        frame=rows[r][2][page]
        for kv,src in enumerate(source):
            dest=backing[kv if storage=="separate" else 0][0]
            for h in range(heads):
                _,off=scalar(pool,frame,lane,kv,h,0)
                dest[guard+off:guard+off+dim]=src[i,h]
    for expected,gpu in backing:
        actual=gpu.cpu()
        if not torch.equal(expected,actual):
            bad=(expected!=actual).nonzero()[0].item()
            raise AssertionError((label,layout,storage,padded,bad,expected[bad].item(),actual[bad].item()))
    return dict(workload=label,layout=layout,storage=storage,padded_input=padded,
                append_tokens=nnz,written_scalars=2*nnz*heads*dim,
                unchanged_cache_scalars=2*words-2*nnz*heads*dim,guard_scalars=2*guard*len(backing))


def enqueue(function,torch,caches,key,value,arrays,layout,size,batch):
    nnz,heads,dim=key.shape
    if not nnz: return
    strides=(C.c_int64*4)(*caches[0].stride())
    a,b=caches
    rc=function(heads,size,dim,batch,nnz,int(layout=="HND"),a.data_ptr(),b.data_ptr(),strides,
                *(x.data_ptr() for x in arrays[:3]),key.data_ptr(),value.data_ptr(),
                *(x.data_ptr() for x in arrays[3:]),*key.stride()[:2],*value.stride()[:2],
                torch.cuda.current_stream().cuda_stream)
    if rc: raise RuntimeError(f"FlashInfer CUDA status {rc}")


@contextmanager
def append_kernel(nvcc,upstream,arch):
    upstream=Path(upstream).resolve()
    head=subprocess.check_output(["git","-C",str(upstream),"rev-parse","HEAD"],text=True).strip()
    if head!=PIN: raise ValueError(f"expected FlashInfer commit {PIN}, got {head}")
    subprocess.run(["git","-C",str(upstream),"diff","--quiet","HEAD","--","include/flashinfer"],check=True)
    src=Path(__file__).parent / "cuda" / "flashinfer_append.cu"
    with tempfile.TemporaryDirectory() as temp:
        lib=Path(temp)/"append.so"
        flags=["-std=c++17","-O2",f"-arch={arch}","-ccbin","/usr/bin/g++","-shared","-Xcompiler=-fPIC"]
        subprocess.run([nvcc,*flags,"-I"+str(upstream/"include"),str(src),"-o",str(lib)],check=True)
        f=C.CDLL(str(lib)).run_append
        f.argtypes=[C.c_int]*6+[C.c_void_p]*10+[C.c_size_t]*4+[C.c_void_p]
        f.restype=C.c_int
        yield f,dict(upstream_commit=head,flags=flags,probe_sha256=sha256(src.read_bytes()).hexdigest())


def run(nvcc,upstream,arch):
    import torch
    with append_kernel(nvcc,upstream,arch) as (f,metadata):
        results=[launch_case(f,torch,c,l,s,p) for c,l,s,p in product(
                 workloads(),("NHD","HND"),("separate","combined"),(False,True))]
    return dict(gpu=torch.cuda.get_device_name(),torch=torch.__version__,**metadata,runs=results,
                totals={k:sum(r[k] for r in results) for k in ("written_scalars","unchanged_cache_scalars","guard_scalars")})


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--nvcc",default="nvcc");p.add_argument("--source",default=".tools/flashinfer")
    p.add_argument("--arch",default="sm_120")
    args=p.parse_args()
    print(json.dumps(run(args.nvcc,args.source,args.arch),indent=2))
