"""Compare minimum data-movement scopes to compiled Gluon layout conversions."""
import argparse
from dataclasses import replace
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import re

import torch
import triton
from triton._C.libtriton import ir,gluon_ir
from triton.experimental import gluon
from triton.experimental.gluon import language as gl
from triton.experimental.gluon.language._layouts import BlockedLayout,SliceLayout

from layoutlab.routing import Distribution,find_route,verify_route
from research.triton_ownership import assembly,pack_basis


@gluon.jit
def convert_trace(source,trace,counters,R:gl.constexpr,C:gl.constexpr,
                  START:gl.constexpr,END:gl.constexpr,PACK:gl.constexpr,ASM:gl.constexpr,CONS:gl.constexpr):
    rows=gl.arange(0,R,layout=gl.constexpr(SliceLayout(1,START)))
    cols=gl.arange(0,C,layout=gl.constexpr(SliceLayout(0,START)))
    logical=rows[:,None]*C+cols[None,:]
    # This impure operation pins the input loads to the source layout.
    words=gl.inline_asm_elementwise("ld.global.u32 $0, [$1];","=r,l",[source+logical],
                                    dtype=gl.int32,is_pure=False,pack=1)
    moved=gl.convert_layout(words,END)
    gl.inline_asm_elementwise(ASM,CONS,[moved,trace,counters],dtype=gl.int32,is_pure=False,pack=PACK)


def topology(layout):
    return Distribution(tuple(layout.shape),tuple(len(x) for x in
                       (layout.reg_bases,layout.lane_bases,layout.warp_bases,layout.block_bases)),pack_basis(layout))


def cases(builder):
    def exported(shape,layout):
        return builder.to_linear_layout(layout._to_ir(builder),list(shape))
    shape=(16,64)
    start=BlockedLayout([1,2],[4,8],[2,2],[1,0])
    s=exported(shape,start)
    yield "same",start,s,s
    yield "register-swap",start,s,replace(s,reg_bases=[s.reg_bases[1],s.reg_bases[0],*s.reg_bases[2:]])
    yield "lane-swap",start,s,replace(s,lane_bases=[s.lane_bases[1],s.lane_bases[0],*s.lane_bases[2:]])
    yield "lane-warp-swap",start,s,replace(s,lane_bases=[s.warp_bases[0],*s.lane_bases[1:]],
                                          warp_bases=[s.lane_bases[0],*s.warp_bases[1:]])
    repeated=BlockedLayout([1,2],[1,32],[1,4],[1,0])
    s=exported((1,2),repeated)
    yield "replicated-owners",repeated,s,s
    # Both distributions here come directly from the compiler's blocked-layout
    # exporter. Every source lane owns both values; each destination lane
    # requests one of them in both of its register slots.
    lane_replicas=BlockedLayout([2,1],[1,32],[1,4],[1,0])
    yield "replica-selection",repeated,s,exported((1,2),lane_replicas)


def probe(name,start,s,d):
    src,dst=topology(s),topology(d)
    proof=find_route(src,dst)
    assert verify_route(src,dst,proof)
    shape=src.shape
    n=prod(shape)
    values=torch.arange(n,device="cuda",dtype=torch.int32)*65537+197
    regs=1<<dst.widths[0]
    threads=1<<(sum(dst.widths[1:]))
    pack=min(regs,n)
    asm,cons=assembly(regs,pack)
    trace=torch.full((threads,regs),-1,device="cuda",dtype=torch.int32)
    counters=torch.zeros(threads,device="cuda",dtype=torch.int32)
    kernel=convert_trace[(1,)](values,trace,counters,*shape,start,d,pack,asm,cons,num_warps=1<<dst.widths[2])
    counts=counters.cpu().tolist()
    observed=trace.cpu().tolist()
    assert counts==[regs]*threads,(name,counts)
    for tid,items in enumerate(observed):
        expected=[dst.logical.apply(tid*regs+k)*65537+197 for k in range(regs)]
        assert expected==items,(name,tid,expected,items)
    ptx=kernel.asm["ptx"]
    # Count instructions in the emitted text. This does not give a dynamic count.
    ops=re.findall(r"\b(?:shfl\.sync\.[a-z.0-9]+|(?:ld|st)\.shared(?:\.[a-z.0-9]+)*|bar\.sync|ldmatrix\.[a-z.0-9]+)\b",ptx)
    return {"case":name,"shape":shape,"slots_verified":threads*regs,"source":src.describe(),
            "destination":dst.describe(),"routing_certificate":proof,
            "ptx_communication_opcodes":{op:ops.count(op) for op in sorted(set(ops))},
            "ptx_sha256":sha256(ptx.encode()).hexdigest()}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case",action="append")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    ctx=ir.context(); ir.load_dialects(ctx); b=gluon_ir.GluonOpBuilder(ctx)
    results=[]
    for name,start,s,d in cases(b):
        if a.case and name not in a.case: continue
        row=probe(name,start,s,d)
        print(name,row["routing_certificate"]["minimum_scope"],row["ptx_communication_opcodes"],flush=True)
        results.append(row)
    if a.output: a.output.write_text(json.dumps({"gpu":torch.cuda.get_device_name(),"triton":triton.__version__,
                                      "cases":results},indent=2)+"\n")
