"""Emit and validate thread-local register selection for certified routes."""
import argparse
import json
from math import prod
from pathlib import Path
import re

import torch
from triton._C.libtriton import ir,gluon_ir
from triton.experimental import gluon
from triton.experimental.gluon import language as gl
from triton.experimental.gluon.language._layouts import SliceLayout

from layoutlab.bitlinear import BitMap
from layoutlab.routing import find_route,verify_route
from research.triton_conversion import cases,topology


@gluon.jit
def local_trace(source,trace,R:gl.constexpr,C:gl.constexpr,START:gl.constexpr,
                SRC_REGS:gl.constexpr,ASM:gl.constexpr,CONS:gl.constexpr):
    rows=gl.arange(0,R,layout=gl.constexpr(SliceLayout(1,START)))
    cols=gl.arange(0,C,layout=gl.constexpr(SliceLayout(0,START)))
    logical=rows[:,None]*C+cols[None,:]
    words=gl.inline_asm_elementwise("ld.global.u32 $0, [$1];","=r,l",[source+logical],
                                    dtype=gl.int32,is_pure=False,pack=1)
    gl.inline_asm_elementwise(ASM,CONS,[words,trace],dtype=gl.int32,is_pure=False,pack=SRC_REGS)


def local_assembly(src,dst,proof):
    if not verify_route(src,dst,proof) or proof["minimum_scope"]!="thread":
        raise ValueError("A verified thread-local route is required")
    s,d=src.widths[0],dst.widths[0]
    inputs,outputs=1<<s,1<<d
    if inputs>prod(src.shape):
        raise ValueError("Gluon pack size cannot exceed the logical element count")
    if src.widths[3] or dst.widths[3]:
        raise ValueError("This native test emits a single CTA")
    route=BitMap.parse(proof["attempts"][-1]["route"])
    mask=inputs-1
    tid_terms=[(1<<bit,col&mask) for bit,col in enumerate(route.columns[d:]) if col&mask]
    text=["{",".reg .u32 tid, selector, value, test;",".reg .u64 offset, ptr;",".reg .pred pred;",
          "mov.u32 tid, %tid.x;", f"mul.wide.u32 offset, tid, {outputs*4};",
          f"add.u64 ptr, offset, ${2*inputs};"]
    for j in range(outputs):
        fixed=route.apply(j)&mask
        if not tid_terms:
            text.append(f"st.global.u32 [ptr+{j*4}], ${inputs+fixed};")
            continue
        text.append(f"mov.u32 selector, {fixed};")
        for tid_bit,value in tid_terms:
            text.extend([f"and.b32 test, tid, {tid_bit};","setp.ne.u32 pred, test, 0;",
                         f"@pred xor.b32 selector, selector, {value};"])
        text.append(f"mov.u32 value, ${inputs};")
        for i in range(1,inputs):
            text.extend([f"setp.eq.u32 pred, selector, {i};",f"@pred mov.u32 value, ${inputs+i};"])
        text.append(f"st.global.u32 [ptr+{j*4}], value;")
    text.extend(f"mov.u32 ${i}, 0;" for i in range(inputs))
    text.append("}")
    return "\n".join(text),",".join(["=r"]*inputs+["r"]*inputs+["l"]*inputs)


def run():
    ctx=ir.context(); ir.load_dialects(ctx); builder=gluon_ir.GluonOpBuilder(ctx)
    rows=[]
    for name,start,s,d in cases(builder):
        src,dst=topology(s),topology(d)
        p=find_route(src,dst)
        if p["minimum_scope"]!="thread": continue
        asm,cons=local_assembly(src,dst,p)
        n=prod(src.shape)
        values=torch.arange(n,device="cuda",dtype=torch.int32)*65537+197
        output=torch.full((1<<dst.logical.input_bits,),-1,device="cuda",dtype=torch.int32)
        compiled=local_trace[(1,)](values,output,*src.shape,start,1<<src.widths[0],asm,cons,
                                    num_warps=1<<src.widths[2])
        expected=[dst.logical.apply(i)*65537+197 for i in range(len(output))]
        assert output.cpu().tolist()==expected
        ptx=compiled.asm["ptx"]
        comm=re.findall(r"\b(?:shfl\.sync\.[a-z.0-9]+|(?:ld|st)\.shared(?:\.[a-z.0-9]+)*|bar\.sync)\b",ptx)
        if comm: raise AssertionError((name,comm))
        rows.append({"case":name,"slots_verified":len(output),"communication_opcodes":comm,
                     "lane_dependent_selection":"xor.b32 selector" in asm})
    return rows


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    rows=run()
    text=json.dumps(rows,indent=2)+"\n"
    if a.output: a.output.write_text(text)
    print(text,end="")
