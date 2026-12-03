"""Independently decode the archived nvcc entries into Coq's small-step semantics."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import re

from .certificate import kernel_artifact

SPECIAL = {"%ctaid.x":5,"%ctaid.y":6,"%tid.x":7,"%tid.y":8,"%ntid.x":9,"%ntid.y":10}
BINARY = {"add.s32":"Add32","sub.s32":"Sub32","add.s64":"Add64","mul.wide.u32":"WideMul32",
          "and.b32":"And32","xor.b32":"Xor32","shl.b64":"ShiftL64","shr.u32":"ShiftR32"}


def decode_entry(name,header,body):
    # Decode register-file IDs and branch targets independently of the SMT parser.
    params = [p.strip() for p in header.split(",")]
    abi = [".u64 .ptr .align 1"]*2+[".u32"]*3
    param_names = {}
    if len(params)!=len(abi):
        raise ValueError("Unexpected entry parameter count")
    for i,(raw,expected) in enumerate(zip(params,abi,strict=True)):
        prefix=f".param {expected} "
        raw=" ".join(raw.split())
        if not raw.startswith(prefix) or not re.fullmatch(r"\w+",raw[len(prefix):]):
            raise ValueError("Nonconforming argument declaration")
        param_names[raw[len(prefix):]]=i
    if len(param_names)!=5:
        raise ValueError("Duplicate parameter")
    regs,labels,ops={},{},[]
    for line in map(str.strip,body.splitlines()):
        if not line: continue
        if line.startswith(".reg"):
            m=re.fullmatch(r"\.reg\s+\.(pred|b32|b64)\s+(%\w+)<([0-9]+)>;",line)
            if not m or int(m[3])>2048: raise ValueError("Unsupported register declaration")
            for i in range(int(m[3])):
                n=m[2]+str(i)
                if n in regs: raise ValueError("Duplicate register")
                regs[n]=(len(regs),m[1])
        elif line.endswith(":"):
            label=line[:-1]
            if label in labels: raise ValueError("Duplicate label")
            labels[label]=len(ops)
        else:
            if not line.endswith(";"): raise ValueError("Expected a complete instruction")
            ops.append(line[:-1].split())
    def reg(s,t):
        if s not in regs or regs[s][1]!=t: raise ValueError(f"Expected {t} register {s!r}")
        return regs[s][0]
    def operand(s,t):
        if re.fullmatch(r"-?\d+",s): return f"(Immediate ({s})%Z)"
        return f"(Register {reg(s,t)})"
    def registers(raw,t):
        return "["+";".join(str(reg(r,t))+"%nat" for r in raw)+"]"
    result=[]
    for pc,words in enumerate(ops):
        op=words[0]
        operands="".join(words[1:]).split(",") if len(words)>1 else []
        def assign(dst,t,expr): return f"SetReg {reg(dst,t)} ({expr})"
        if op=="ret" and not operands:
            inst="Return"
        elif op.startswith("@") and len(words)==3 and words[1]=="bra" and pc<labels.get(words[2],-1)<len(ops):
            inst=f"Branch {reg(op[1:],'pred')} {labels[words[2]]}"
        elif op.startswith("ld.param.") and len(operands)==2:
            dst,arg=operands
            if not (arg.startswith("[") and arg.endswith("]")): raise ValueError("Unknown parameter load")
            n=param_names[arg[1:-1]]
            t="b64" if n<2 else "b32"
            if op!="ld.param."+t: raise ValueError("Wrong load width")
            inst=assign(dst,t,f"Input {n}")
        elif op=="mov.u32" and len(operands)==2 and operands[1] in SPECIAL:
            inst=assign(operands[0],"b32",f"Input {SPECIAL[operands[1]]}")
        elif op=="mov.b32" and len(operands)==2 and re.fullmatch(r"-?\d+",operands[1]):
            inst=assign(operands[0],"b32",f"Constant32 ({operands[1]})%Z")
        elif op in BINARY and len(operands)==3:
            dst,a,b=operands
            input_type="b64" if op in ("add.s64","shl.b64") else "b32"
            out_type="b64" if op=="mul.wide.u32" else input_type
            inst=assign(dst,out_type,f"Arithmetic {BINARY[op]} {operand(a,input_type)} {operand(b,'b32' if op=='shl.b64' else input_type)}")
        elif op=="mad.lo.s32" and len(operands)==4:
            dst,*xs=operands
            inst=assign(dst,"b32","Mad32 "+" ".join(str(reg(x,"b32")) for x in xs))
        elif op in ("setp.ge.u32","setp.gt.s32") and len(operands)==3:
            dst,a,b=operands
            pred="UnsignedGE" if op=="setp.ge.u32" else "SignedGT"
            inst=assign(dst,"pred",f"Compare {pred} {reg(a,'b32')} {reg(b,'b32')}")
        elif op=="or.pred" and len(operands)==3:
            dst,a,b=operands
            inst=assign(dst,"pred",f"PredOr {reg(a,'pred')} {reg(b,'pred')}")
        elif op in ("cvt.u64.u32","cvta.to.global.u64") and len(operands)==2:
            dst,x=operands
            term=f"WidenU32 {reg(x,'b32')}" if op.startswith("cvt.") else f"ConvertGlobal {reg(x,'b64')}"
            inst=assign(dst,"b64",term)
        elif op in ("ld.global.b32","st.global.b32","ld.global.v4.b32","st.global.v4.b32"):
            load=op.startswith("ld.")
            if load: *values,addr=operands
            else: addr,*values=operands
            if ".v4." in op:
                raw=",".join(values)
                if not raw.startswith("{") or not raw.endswith("}"): raise ValueError("Missing vector braces")
                values=raw[1:-1].split(",")
            if len(values)!=(4 if ".v4." in op else 1) or not re.fullmatch(r"\[%\w+\]",addr):
                raise ValueError("Unsupported memory operands")
            ptr=reg(addr[1:-1],"b64")
            ids=registers(values,"b32")
            inst=f"Load {ids} {ptr}" if load else f"Store {ptr} {ids}"
        else:
            raise ValueError(f"Unsupported instruction in Coq frontend: {words}")
        result.append(inst)
    return result


def read_programs(text):
    lines=[line.split("//")[0].strip() for line in text.splitlines()]
    lines=[line for line in lines if line]
    if lines[:3]!=[".version 9.2",".target sm_120",".address_size 64"]:
        raise ValueError("Expected the archived PTX ABI")
    lines=iter(lines[3:])
    programs={}
    for entry in lines:
        m=re.fullmatch(r"\.visible\s+\.entry\s+(\w+)\(",entry)
        if not m or m[1] in programs: raise ValueError("Invalid entry")
        header=[]
        for line in lines:
            if line==")": break
            header.append(line)
        if next(lines,None)!="{": raise ValueError("Expected entry body")
        body=[]
        for line in lines:
            if line=="}": break
            body.append(line)
        else: raise ValueError("Unexpected end of PTX")
        programs[m[1]]=decode_entry(m[1]," ".join(header),"\n".join(body))
    return programs


def expected(name):
    live="(r <? rows) && (c <? cols)"
    if name=="transpose_causal":
        return f"if {live} && (c+rows <=? r+cols) then transfer mem 1 (4*(r*pitch+c)) (4*(c*rows+r)) else []"
    if name=="xor_gather":
        return f"if {live} then transfer mem 1 (4*(r*pitch+Z.lxor c (r mod 8))) (4*(r*cols+c)) else []"
    if name=="column_halo":
        return ("if (r <? rows) && (c <? cols+2) then "
                "if (1 <=? c) && (c <=? cols) then transfer mem 1 (4*(r*pitch+c-1)) (4*(r*(cols+2)+c)) "
                "else halo_write (4*(r*(cols+2)+c)) else []")
    if name=="copy_quads":
        return "if (r <? rows) && (c <? cols/4) then transfer mem 4 (4*(r*pitch+4*c)) (4*(r*cols+4*c)) else []"
    raise ValueError("Unknown layout contract")


def render(ptx,name):
    ops=read_programs(ptx)[name]
    body=";\n".join("  "+op for op in ops)
    extra="pitch mod 4=0 -> cols mod 4=0 -> " if name=="copy_quads" else ""
    prepare = {"transpose_causal":"",
               "xor_gather":"pose proof (Z.mod_pos_bound r 8 ltac:(lia)) as Hmod. "
                            "pose proof (xor_field_bound c r Hc) as Hxor. "
                            "rewrite (Z.lxor_comm c (r mod 8)).",
               "column_halo":"change (u32 (-1515870811)) with 2779096485. "
                             "destruct (Z.eq_dec c 0) as [Hcz|Hcz]; [subst c|].",
               "copy_quads":"pose proof (Z.div_mod pitch 4 ltac:(lia)) as Ep. "
                            "pose proof (Z.div_mod cols 4 ltac:(lia)) as Ec. "
                            "rewrite Hpitch4 in Ep. rewrite Hcols4 in Ec. "
                            "assert (0<=pitch/4<=2048) by lia. assert (0<=cols/4<=1024) by lia."}[name]
    return f"""From Coq Require Import ZArith Bool Lia List.
From LayoutLab Require Import PtxTrace.
Import ListNotations.
Open Scope Z_scope.

Definition code : list instruction := [
{body}].

Theorem compiled_reads : forall rows cols pitch bx by_ tx ty mem,
  1<=rows<=4096 -> 1<=cols<=4096 -> cols<=pitch<=8192 ->
  0<=bx<256 -> 0<=by_<1024 -> 0<=tx<32 -> 0<=ty<4 -> {extra}
  let r:=by_*4+ty in let c:=bx*32+tx in
  execute code (arguments rows cols pitch bx by_ tx ty) mem = Some ({expected(name)}).
Proof.
  intros rows cols pitch bx by_ tx ty mem Hrows Hcols Hpitch Hbx Hby Htx Hty.
  {'intros Hpitch4 Hcols4.' if name=='copy_quads' else ''}
  cbv zeta.
  expose_ptx code.
  remember (by_*4+ty) as r eqn:Er.
  remember (bx*32+tx) as c eqn:Ec0.
  assert (Hr:0<=r<4096) by lia. assert (Hc:0<=c<8192) by lia.
  clear Er Ec0 Hbx Hby Htx Hty bx by_ tx ty.
  {prepare}
  all: finish_layout.
Qed.
Print Assumptions compiled_reads.
"""


def negative_example(name,control):
    """Check the stored physical position with an injective initial source word pattern."""
    variants = {
        "transpose_causal":("top_left","c+rows <=? r+cols","c <=? r"),
        "xor_gather":("plain_column","Z.lxor c (r mod 8)","c"),
        "column_halo":("zero_halo","halo_write (4*(r*(cols+2)+c))",
                       "[Write Destination (4*(r*(cols+2)+c)) [0]]"),
        "copy_quads":("reversed_words","transfer mem 4","reversed_transfer mem 4"),
    }
    variant,old,new=variants[name]
    if control["entry"]!=name or control["variant"]!=variant:
        raise ValueError("Unexpected negative comparison")
    w=control["witness"]["inputs"]
    keys=("rows","cols","pitch","bx","by","tx","ty")
    if any(type(w[k]) is not int or w[k]<0 for k in keys):
        raise ValueError("Malformed physical coordinates")
    args=" ".join(str(w[k]) for k in keys)
    defs="\n".join(f"  let {k} := ({w[k]})%Z in" for k in keys[:3])
    r,c=w["by"]*4+w["ty"],w["bx"]*32+w["tx"]
    altered=expected(name).replace(old,new)
    if altered==expected(name):
        raise ValueError("Negative contract identical")
    return f"""
Definition reversed_transfer (mem:memory) count src dst :=
  let ws:=fetch_words mem Source src count in [Read Source src ws;Write Destination dst (rev ws)].
Example concrete_control_differs :
{defs}
  let r:=({r})%Z in let c:=({c})%Z in
  let mem:memory := fun _ byte => byte/4 in
  execute code (arguments {args}) mem <> Some ({altered}).
Proof. vm_compute; discriminate. Qed.
Print Assumptions concrete_control_differs.
"""


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ptx",type=Path)
    p.add_argument("entry")
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--controls",type=Path)
    a=p.parse_args()
    raw=a.ptx.read_bytes()
    record={"entry":a.entry,"ptx_sha256":sha256(raw).hexdigest()}
    source=render(raw.decode(),a.entry)
    controls=a.controls
    if controls:
        case,=[c for c in json.loads(controls.read_text()) if c["entry"]==a.entry]
        source+=negative_example(a.entry,case)
        record["negative_variant"]=case["variant"]
        record["negative_inputs"]=case["witness"]["inputs"]
    kernel_artifact(record,source,a.directory,a.replay)
    print("Coq checked the compiled read/write trace for all input shapes and source contents in the theorem")
