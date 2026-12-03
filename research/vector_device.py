"""Check CUDA float4 ownership, output values, multiplicity and guard cells."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import tempfile

from layoutlab.oracle import enumerate_view
from research.vector_partition import models


def run(nvcc,arch):
    src=Path(__file__).parent / "cuda" / "vector_copy.cu"
    widths=[*range(1,10),15,16,17,31,32,33,63,64,65,513,1025]
    shapes=list(product((1,2,5),widths,range(4)))
    flags=["-std=c++17","-O2","-ccbin","/usr/bin/g++",f"-arch={arch}"]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"copy"
        ptx=Path(tmp)/"copy.ptx"
        subprocess.run([nvcc,*flags,str(src),"-o",str(exe)],check=True)
        subprocess.run([nvcc,*flags,"--ptx",str(src),"-o",str(ptx)],check=True)
        assembly=ptx.read_text()
        proc=subprocess.run([str(exe)],input="".join(f"{r} {w} {s}\n" for r,w,s in shapes),
                            capture_output=True,text=True,check=True)
    ops={m.group(0):int(m.group(1))*int(m.group(2))
         for m in re.finditer(r"\b(?:ld|st)\.global(?:\.[a-z0-9]+)*?\.v(\d+)\.[bsuf](\d+)\b",assembly)}
    has_vector_pair=all(any(op.startswith(kind) and bits==128 for op,bits in ops.items())
                        for kind in ("ld.","st."))
    parts=models()["exact"]["pieces"]
    tally=Counter()
    for (r,w,s),tags in zip(shapes,proc.stdout.splitlines(),strict=True):
        expected=[None]*(r*w)
        for j,view in enumerate(parts,1):
            t=enumerate_view(view,{"R":r,"W":w,"S":s})
            for (row,col),(_,element) in t.cells.items():
                i=row*w+col
                assert element==s+i and expected[i] is None
                expected[i]=str(j)
        assert all(expected) and "".join(expected)==tags,(r,w,s)
        tally.update(tags)
    return {"gpu":proc.stderr.strip(),"cases":len(shapes),"elements":sum(tally.values()),
            "prefix_elements":tally["1"],"vector_elements":tally["2"],"tail_elements":tally["3"],
            "guard_cells_checked":sum(s+4 for _,_,s in shapes),"widths":widths,"rows":[1,2,5],
            "allocation_offsets_in_floats":[0,1,2,3],"flags":flags,"vector_ptx_opcode_width_bits":ops,"has_128_bit_ptx_load_and_store":has_vector_pair,
            "source_sha256":sha256(src.read_bytes()).hexdigest(),
            "tag_output_sha256":sha256(proc.stdout.encode()).hexdigest()}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--nvcc",default="nvcc")
    p.add_argument("--arch",default="sm_120")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=run(a.nvcc,a.arch)
    text=json.dumps(result,indent=2)+"\n"
    if a.output: a.output.write_text(text)
    print(text,end="")
