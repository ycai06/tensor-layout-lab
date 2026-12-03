"""Instrument the archived PTX's actual store operands and count writers per output word."""
import argparse
from array import array
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from research.ptx_device import Driver,transfers
from layoutlab.ptx import parse


def instrument(text):
    kernels=parse(text)
    source=[]
    current=None
    sites=Counter()
    for line in text.splitlines():
        m=re.fullmatch(r"\s*\.visible\s+\.entry\s+(\w+)\(",line)
        if m:
            current=m[1]
        if current and line.strip()==")":
            source[-1]+=","
            source.append(f"    .param .u64 .ptr .align 1 {current}_count")
        source.append(line)
        if current and line.strip()=="{":
            source.extend(["    .reg .b64 %own<6>;", "    .reg .b32 %ticket<2>;"])
        elif current and (m:=re.match(r"\s*st.global(\.v4)?\.b32\s+\[(%\w+)\],",line)):
            sites[current]+=1
            # Add observations immediately after the store. Its original control
            # flow, address register and stored values are left in the program.
            source.extend([f"    ld.param.b64 %own0, [{current}_param_1];",
                           f"    ld.param.b64 %own1, [{current}_count];",
                           "    cvta.to.global.u64 %own2, %own0;",
                           "    cvta.to.global.u64 %own3, %own1;",
                           f"    sub.s64 %own4, {m[2]}, %own2;",
                           "    add.s64 %own5, %own3, %own4;"])
            for i in range(4 if m[1] else 1):
                offset=f"+{4*i}" if i else ""
                source.append(f"    atom.global.add.u32 %ticket1, [%own5{offset}], 1;")
        if current and line.strip()=="}":
            current=None
    expected={name:sum(i.op.startswith("st.global") for i in k.code) for name,k in kernels.items()}
    if sites!=expected or set(sites)!=set(kernels):
        raise ValueError("A store instruction could not be instrumented")
    return "\n".join(source)+"\n",dict(sites)


def audit(ptx):
    patched,sites=instrument(ptx)
    d=Driver()
    totals={}
    with d.module(patched.encode()) as mod:
        for name in sites:
            counts=Counter()
            for r in (1,2,4,5,17,35):
                for c in (1,3,4,7,31,32,33,63,128,129):
                    cols=4*((c+3)//4) if name=="copy_quads" else c
                    pitch=8*((cols+11)//8)
                    size=r*(cols+2 if name=="column_halo" else cols)
                    guard=16
                    expected=array("I",[0])*size
                    for index,_ in transfers(name,r,cols,pitch):
                        expected[index]+=1
                    if max(expected)>1:
                        raise AssertionError("Independent oracle assigned duplicate writers")
                    src=array("I",[91])*(r*pitch+2*guard)
                    dst=array("I",[17])*(size+2*guard)
                    hits=array("I",[23])*guard+array("I",[0])*size+array("I",[23])*guard
                    with d.upload(src) as s,d.upload(dst) as y,d.upload(hits) as h:
                        d.launch(mod,name,s+4*guard,y+4*guard,r,cols,pitch,(h+4*guard,))
                    if hits[guard:-guard]!=expected or any(v!=23 for v in hits[:guard]+hits[-guard:]):
                        raise AssertionError((name,r,cols,"incorrect store ownership"))
                    counts.update(launches=1,one_writer=sum(expected),no_writer=size-sum(expected),guards=2*guard)
            totals[name]=dict(counts)
    return dict(original_sha256=sha256(ptx.encode()).hexdigest(),instrumented_sha256=sha256(patched.encode()).hexdigest(),
                observed_store_sites=sites,results=totals)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ptx",type=Path)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    text=json.dumps(audit(args.ptx.read_text()),indent=2)+"\n"
    if args.output: args.output.write_text(text)
    print(text,end="")
