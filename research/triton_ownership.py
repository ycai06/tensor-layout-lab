"""Capture logical elements in physical thread slots from live Gluon kernels.

Triton's inline-assembly pack order is implementation-specific. The trace
checks per-thread multisets and reports slot-order agreement separately.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import prod
from pathlib import Path

import torch
import triton
from triton._C.libtriton import gluon_ir,ir
from triton.experimental import gluon
from triton.experimental.gluon import language as gl
from triton.experimental.gluon.language._layouts import BlockedLayout,SliceLayout

from layoutlab.bitlinear import BitMap,certificate,verify_certificate


@gluon.jit
def trace_slots(trace, counts, R:gl.constexpr, C:gl.constexpr, LAYOUT:gl.constexpr,
                REGISTERS:gl.constexpr, ASM:gl.constexpr, CONSTRAINTS:gl.constexpr):
    rows=gl.arange(0,R,layout=gl.constexpr(SliceLayout(1,LAYOUT)))
    cols=gl.arange(0,C,layout=gl.constexpr(SliceLayout(0,LAYOUT)))
    logical=rows[:,None]*C+cols[None,:]
    gl.inline_asm_elementwise(asm=ASM,constraints=CONSTRAINTS,args=[logical,trace,counts],
                              dtype=gl.int32,is_pure=False,pack=REGISTERS)


def assembly(regs,pack):
    # Use a per-thread ordinal so the rare case pack < registers can also
    # capture repeated logical coordinates. Bound every instrumentation write.
    code=["{", ".reg .u32 tid, ordinal, slot;", ".reg .u64 byteoff, ptr, counter;",
          ".reg .pred valid;", "mov.u32 tid, %tid.x;", "mul.wide.u32 byteoff, tid, 4;",
          f"add.u64 counter, byteoff, ${3*pack};",
          f"atom.global.add.u32 ordinal, [counter], {pack};",
          f"setp.le.u32 valid, ordinal, {regs-pack};",
          f"mad.lo.u32 slot, tid, {regs}, ordinal;", "mul.wide.u32 byteoff, slot, 4;",
          f"add.u64 ptr, byteoff, ${2*pack};"]
    code.extend(f"@valid st.global.u32 [ptr+{4*i}], ${pack+i};" for i in range(pack))
    code.extend(f"mov.u32 ${i}, 0;" for i in range(pack))
    code.append("}")
    return "\n".join(code),",".join(["=r"]*pack+["r"]*pack+["l"]*(2*pack))


def multidim(i,dimensions,order):
    coords=[0]*len(dimensions)
    for a in order:
        i,coords[a]=divmod(i,dimensions[a])
    if i: raise ValueError("Index exceeds hardware tile")
    return coords


def blocked_index(spec,shape,reg,lane,warp):
    sizes,lanes,warps,order=spec
    tile=tuple(a*b*c for a,b,c in zip(sizes,lanes,warps))
    repeat,logical_reg=divmod(reg,prod(sizes))
    r=multidim(logical_reg,sizes,order)
    l=multidim(lane,lanes,order)
    w=multidim(warp,warps,order)
    tile_index=multidim(repeat,[max(1,n//t) for n,t in zip(shape,tile)],order)
    return tuple((t*ti+(wi*li+lj)*si+ri)%n
                 for t,ti,wi,li,lj,si,ri,n in zip(tile,tile_index,w,lanes,l,sizes,r,shape))


def pack_basis(linear):
    if linear.block_bases: raise ValueError("Probe uses one CTA")
    shape=linear.shape
    scales=[prod(shape[i+1:]) for i in range(len(shape))]
    def pack(vector): return sum(v*s for v,s in zip(vector,scales,strict=True))
    return BitMap(prod(shape).bit_length()-1,tuple(pack(v) for v in
                  [*linear.reg_bases,*linear.lane_bases,*linear.warp_bases]))


def probe(shape,spec,builder):
    layout=BlockedLayout(*spec)
    linear=builder.to_linear_layout(layout._to_ir(builder),shape)
    transform=pack_basis(linear)
    proof=certificate(transform)
    assert verify_certificate(transform,proof)
    regs=1<<len(linear.reg_bases)
    warps=prod(spec[2])
    threads=warps*32
    output=torch.full((threads,regs),-1,device="cuda",dtype=torch.int32)
    counts=torch.zeros(threads,device="cuda",dtype=torch.int32)
    pack=min(regs,prod(shape))
    asm,cons=assembly(regs,pack)
    kernel=trace_slots[(1,)](output,counts,*shape,layout,pack,asm,cons,num_warps=warps)
    values=output.cpu().tolist()
    counts=counts.cpu().tolist()
    mismatches=0
    elided=0
    for tid,observed in enumerate(values):
        warp,lane=divmod(tid,32)
        expected=[]
        for r in range(regs):
            row,col=blocked_index(spec,shape,r,lane,warp)
            value=row*shape[1]+col
            assert transform.apply(tid*regs+r)==value,(spec,shape,tid,r,value)
            expected.append(value)
        used=counts[tid]
        if not 0<used<=regs or any(v!=-1 for v in observed[used:]):
            raise AssertionError(("unexpected trace count",shape,tid,used))
        observed=observed[:used]
        elided+=regs-used
        if set(expected)!=set(observed) or Counter(observed)-Counter(expected):
            raise AssertionError((shape,spec,tid,expected,observed))
        if used==regs: mismatches+=sum(a!=b for a,b in zip(expected,observed))
    return {"shape":shape,"layout":spec,"slots":threads*regs,"registers_per_thread":regs,
            "logical_elements":prod(shape),"image_rank":proof["rank"],
            "copies_per_element":(threads*regs)//prod(shape),"slot_order_differences":mismatches,"elided_replica_slots":elided,"observed_slots":sum(counts),
            "basis":transform.describe(),"ptx_sha256":sha256(kernel.asm["ptx"].encode()).hexdigest()}


def run():
    ctx=ir.context()
    ir.load_dialects(ctx)
    builder=gluon_ir.GluonOpBuilder(ctx)
    a=([1,2],[4,8],[2,2],[1,0])
    b=([2,4],[16,2],[2,2],[0,1])
    inputs=[([8,32],a),([16,64],a),([4,8],a),([1,8],a),([4,4],b),([1,1],b),
            ([8,32],b),([64,16],b),([8,128],([4,1],[8,4],[1,4],[0,1]))]
    rows=[probe(s,l,builder) for s,l in inputs]
    return {"triton":triton.__version__,"torch":torch.__version__,"gpu":torch.cuda.get_device_name(),
            "cases":rows,"physical_slots":sum(r["slots"] for r in rows),
            "slot_order_differences":sum(r["slot_order_differences"] for r in rows)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    data=run()
    if a.output: a.output.write_text(json.dumps(data,indent=2)+"\n")
    for item in data["cases"]: print(item["shape"],item["slots"],item["copies_per_element"],item["slot_order_differences"])
