"""Compare actual CuTe device indexing to view composition and affine bit maps."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from layoutlab.bitlinear import BitMap,certificate,verify_certificate,swizzle_map,warp_read_degree
from layoutlab.oracle import enumerate_view
from layoutlab.point import PointView


PIN="b18df7d206c53394bcdbd71dca917fed0842e684"


def as_view(n,bits,base,shift):
    if bits==0: return {"shape":[n]}
    if n%(1<<(base+abs(shift)+bits)): raise ValueError("Expected complete swizzle blocks")
    # Form outer / high field / gap / low field / unaffected low bits.
    ops=[{"op":"tile","axis":0,"size":s} for s in
         (1<<base,1<<bits,1<<(abs(shift)-bits),1<<bits)]
    dest,source=(3,1) if shift>0 else (1,3)
    ops.append({"op":"swizzle","axis":dest,"source":source,"bits":bits})
    ops.extend({"op":"merge","axis":0} for _ in range(4))
    return {"shape":[n],"ops":ops}


def run(cutlass,nvcc,arch):
    header=cutlass/"include/cute/swizzle.hpp"
    commit=subprocess.check_output(["git","-C",str(cutlass),"rev-parse","HEAD"],text=True).strip()
    if commit!=PIN: raise ValueError(f"Expected CUTLASS revision {PIN}")
    src=Path(__file__).parent / "cuda" / "cute_probe.cu"
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"probe"
        flags=["-std=c++17","-O2",f"-arch={arch}","-ccbin","/usr/bin/g++","--expt-relaxed-constexpr"]
        subprocess.run([nvcc,*flags,"-I",str(cutlass/"include"),str(src),"-o",str(exe)],check=True)
        proc=subprocess.run([str(exe)],capture_output=True,text=True,check=True)
    rows=[]
    for line in proc.stdout.splitlines():
        b,m,s,n,*actual=map(int,line.split())
        assert n==len(actual) and n&(n-1)==0
        linear=swizzle_map(n.bit_length()-1,b,m,s)
        proof=certificate(linear)
        spec=as_view(n,b,m,s)
        table=enumerate_view(spec,{})
        point=PointView(spec,{})
        assert table.shape==(n,) and verify_certificate(linear,proof)
        assert linear.then(linear)==BitMap(linear.output_bits,tuple(1<<j for j in range(linear.input_bits)))
        for x,y in enumerate(actual):
            assert table.read((x,))==point.read((x,))==("tensor",y) and linear.apply(x)==y,(b,m,s,x,y)
        row={"parameters":[b,m,s],"n":n,"rank":proof["rank"],
             "device_output_sha256":sha256(bytes().join(v.to_bytes(4,"little") for v in actual)).hexdigest()}
        if n>=1024:
            phys_bits=n.bit_length()-1
            # Lane l reads logical row l of a 32-wide tile, at fixed column 3.
            lanes=BitMap(phys_bits,tuple(1<<(5+i) for i in range(5)),3).then(linear)
            model=warp_read_degree(lanes)
            banks={}
            for l in range(32):
                word=actual[l*32+3]
                banks.setdefault(word%32,set()).add(word)
            observed=Counter(map(len,banks.values()))
            assert observed=={model["distinct_words_per_active_bank"]:model["active_banks"]}
            row["column_read"]=model
        rows.append(row)
    assert len(rows)==7
    return {"cutlass_commit":commit,"header_sha256":sha256(header.read_bytes()).hexdigest(),
            "gpu":proc.stderr.strip(),"flags":flags,"checked_offsets":sum(r["n"] for r in rows),"cases":rows}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cutlass",type=Path,default=Path(".tools/cutlass"))
    p.add_argument("--nvcc",default="nvcc")
    p.add_argument("--arch",default="sm_120")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    data=run(a.cutlass,a.nvcc,a.arch)
    if a.output: a.output.write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(data,indent=2))
