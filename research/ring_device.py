"""Compile constructive optimum schedules and check their transposed, zero-filled outputs."""
import argparse
from array import array
from collections import Counter
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

from layoutlab.certificate import ROOT
from layoutlab.ring_schedule import START,construct
from research.ptx_device import Driver
from research.ring_audit import SELECTED


def entry(t,s,l): return f"optimal_t{t}_s{s}_l{l}"


def cuda_source():
    source=['#include "shared_pipeline.cu"']
    for t,s,l in SELECTED:
        phases=construct(t,s,l)
        if not phases: continue
        source.extend([f'extern "C" __global__ void {entry(t,s,l)}(const unsigned *src,unsigned *dst,int logical) {{',
                       f"  __shared__ __align__(16) unsigned sm[{s}*8*9*4];",
                       f"  src+=blockIdx.x*{t*256}; dst+=blockIdx.x*{t*256};",
                       "  int tid=threadIdx.x,row=tid%8,col=tid/8;",
                       "  int local=(row*9+(col^(row&3)))*4;"])
        prev=START
        for j,p in enumerate(phases):
            for k in range(prev.issued,p.issued):
                source.append(f"  issue<8,8,4,{s}>(sm,src,{k},logical);")
            for k in range(prev.consumed,p.consumed):
                source.extend(["  #pragma unroll",
                               f"  for(int lane=0;lane<4;++lane) dst[({k}*64+tid)*4+lane]=sm[{k%s}*288+local+lane];"])
            if p.published>prev.published:
                source.append(f'  asm volatile("cp.async.wait_group {p.issued-p.published};" ::: "memory");')
            if j<len(phases)-1: source.append("  __syncthreads();")
            prev=p
        source.append("}")
    return "\n".join(source)+"\n"


def audit(ptx):
    stats={}
    drv=Driver()
    with drv.module(ptx) as mod:
        for t,s,l in SELECTED:
            phases=construct(t,s,l)
            if not phases: continue
            name=entry(t,s,l)
            body=ptx.decode().split(".visible .entry "+name+"(",1)[1].split(".visible .entry",1)[0]
            barriers=len(re.findall(r"bar\.sync\s+0;",body))
            if barriers!=len(phases)-1: raise AssertionError((name,"PTX instructions",barriers,len(phases)-1))
            totals=Counter()
            batch=5
            stride=t*256
            guard=16
            for valid in sorted({0,1,3,4,5,stride//2+1,stride-2,stride}):
                src=array("I",((i*2246822519+3)&0xffffffff for i in range(batch*stride+2*guard)))
                dst=array("I",[0xbeef77])*len(src)
                initial=src[:]
                expected=dst[:]
                for b in range(batch):
                    for i in range(stride):
                        tile,j=divmod(i,256)
                        rc,lane=divmod(j,4)
                        r,c=divmod(rc,8)
                        dest=tile*256+(c*8+r)*4+lane
                        base=guard+b*stride
                        expected[base+dest]=src[base+i] if i<valid else 0
                with drv.upload(src) as x,drv.upload(dst) as y:
                    drv.dispatch(mod,name,(batch,1,1),(64,1,1),
                                 [C.c_ulonglong(x+guard*4),C.c_ulonglong(y+guard*4),C.c_int(valid)])
                if dst!=expected or src!=initial: raise AssertionError((name,valid))
                totals.update(launches=1,ctas=batch,copied=batch*valid,zero_filled=batch*(stride-valid),guards=4*guard)
            stats[name]=dict(barriers=barriers,**totals)
    return {"ptx_sha256":sha256(ptx).hexdigest(),"schedules":stats}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ptx",type=Path)
    p.add_argument("--nvcc",type=Path,help="Compile the generated source, or compare it if the PTX already exists")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    src=cuda_source()
    if a.nvcc:
        with tempfile.TemporaryDirectory() as tmp:
            cu=Path(tmp)/"ring.cu"
            dest=Path(tmp)/"ring.ptx"
            cu.write_text(src)
            subprocess.run([a.nvcc,"-ptx","-O3","-arch=compute_120","-I",str(ROOT/"research/cuda"),cu,"-o",dest],check=True)
            if a.ptx.exists() and a.ptx.read_bytes()!=dest.read_bytes(): raise ValueError("PTX regeneration differed")
            if not a.ptx.exists(): a.ptx.write_bytes(dest.read_bytes())
    result=audit(a.ptx.read_bytes())
    result["generated_cuda_sha256"]=sha256(src.encode()).hexdigest()
    result["included_cuda_sha256"]=sha256((ROOT/"research/cuda/shared_pipeline.cu").read_bytes()).hexdigest()
    text=json.dumps(result,indent=2)+"\n"
    if a.output: a.output.write_text(text)
    print(text,end="")
