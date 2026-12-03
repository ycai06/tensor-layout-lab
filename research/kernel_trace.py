"""Compare every scheduled thread slot with writes in instrumented CUDA sources."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import subprocess
import tempfile

from layoutlab.machine_oracle import execute,geometry_shape
from layoutlab.oracle import enumerate_view
from research.kernel_launch import gelu,norm_gradient


CUDA_DIR = Path(__file__).resolve().parent / "cuda"


def instrument(path,before,after):
    source=path.read_bytes()
    text=source.decode()
    if text.count(before)!=1:
        raise RuntimeError(f"Expected exactly one matching write in {path}")
    return text.replace(before,after),sha256(source).hexdigest()


def experiment(engine,nvcc,arch):
    forward,fhash=instrument(engine/"cuda/forward.cu","if (i < count) out[i] =",
                             "if (i < count) out[layout_trace::record(i)] =")
    backward,bhash=instrument(engine/"cuda/backward.cu","dx[base+c] = inv",
                              "dx[layout_trace::record(base+c)] = inv")
    code="\n".join([(CUDA_DIR/"trace_header.cuh").read_text(),forward,backward,(CUDA_DIR/"trace_driver.cuh").read_text()])
    cases=[(0,1,n) for n in (1,31,255,256,257,511,512,513,8191)]
    cases.extend((1,r,w) for r,w in [(1,1),(1,31),(1,32),(1,33),(3,127),(4,128),
                                      (5,129),(7,255),(8,256),(9,257),(5,4097)])
    with tempfile.TemporaryDirectory() as tmp:
        src,exe=Path(tmp)/"trace.cu",Path(tmp)/"trace"
        src.write_text(code)
        flags=["-std=c++17",f"-arch={arch}","-O2","-ccbin","/usr/bin/g++"]
        subprocess.run([nvcc,*flags,str(src),"-o",str(exe)],check=True)
        proc=subprocess.run([str(exe)],input="".join(f"{m} {r} {w}\n" for m,r,w in cases),
                            text=True,capture_output=True,check=True)
    lines=proc.stdout.splitlines()
    if len(lines)!=3*len(cases): raise AssertionError("Incomplete native output")
    records=[]
    counts=Counter()
    for i,(mode,r,w) in enumerate(cases):
        observed_grid=tuple(map(int,lines[3*i].split()))
        calls=list(map(int,lines[3*i+1].split()))
        actual=list(map(int,lines[3*i+2].split()))
        spec=norm_gradient() if mode else gelu(2**31-256)
        params={"R":r,"W":w} if mode else {"N":r*w}
        table=enumerate_view(spec["layout"],params)
        shape=tuple(geometry_shape(spec["geometry"],params))
        assert table.shape==shape and observed_grid==(*shape[:2],0),(mode,r,w,shape,observed_grid)
        chunks=shape[2] if mode else 1
        expected_counts=[0]*prod(shape[:2])
        active=0
        for j,coords in enumerate(product(*(range(n) for n in shape))):
            read=table.read(coords)
            expected=read[1] if read is not None else None
            value=execute(spec["program"],params,coords)
            assert value==expected,(mode,r,w,coords,value,expected)
            assert actual[j]==(-1 if expected is None else expected),(mode,r,w,coords,actual[j],expected)
            if expected is not None:
                active+=1
                expected_counts[j//chunks]+=1
        assert len(actual)==prod(shape) and calls==expected_counts and active==r*w
        counts.update(shapes=1,slots=len(actual),writes=active,suppressed=len(actual)-active)
        records.append(dict(kernel="norm_grad" if mode else "gelu",rows=r,width=w,shape=shape,writes=active,
                            trace_sha256=sha256(lines[3*i+2].encode()).hexdigest()))
    return dict(gpu=proc.stderr.strip(),flags=flags,forward_source_sha256=fhash,
                backward_source_sha256=bhash,instrumented_translation_unit_sha256=sha256(code.encode()).hexdigest(),
                counts=dict(counts),cases=records)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine",type=Path,default=Path("../gpt-engine"))
    parser.add_argument("--nvcc",default="nvcc")
    parser.add_argument("--arch",default="sm_120")
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    result=experiment(args.engine,args.nvcc,args.arch)
    if args.output: args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result["counts"],indent=2))
