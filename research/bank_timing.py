"""Repeated randomized dependent shared-load timings, with output verification."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import random
from statistics import median
import subprocess
import tempfile

from layoutlab.bitlinear import BitMap,swizzle_map,warp_read_degree
from research.cute_swizzle import PIN


def experiment(cutlass,nvcc,arch,seed):
    rng=random.Random(seed)
    source=Path(__file__).parent / "cuda" / "shared_chase.cu"
    commit=subprocess.check_output(["git","-C",str(cutlass),"rev-parse","HEAD"],text=True).strip()
    if commit!=PIN: raise ValueError("Wrong CuTe source revision")
    names=["plain","xor2","xor4","xor5","reverse5","broadcast"]
    parameters=[(0,0,0),(2,0,5),(4,0,5),(5,0,5),(5,0,-5),(0,0,0)]
    low,high=257,1281
    rounds=13
    runs=[(i,low) for i in range(len(names))]
    experiment_order=[]
    for _ in range(rounds):
        batch=[(i,n) for i in range(len(names)) for n in (low,high)]
        rng.shuffle(batch)
        experiment_order.append(batch)
        runs.extend(batch)
    flags=["-std=c++17","-O2",f"-arch={arch}","-ccbin","/usr/bin/g++","--expt-relaxed-constexpr"]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"bank"
        subprocess.run([nvcc,*flags,"-I",str(cutlass/"include"),str(source),"-o",str(exe)],check=True)
        result=subprocess.run([str(exe)],input="".join(f"{m} {n}\n" for m,n in runs),
                              capture_output=True,text=True,check=True)
    measurements=[list(map(int,line.split())) for line in result.stdout.splitlines()]
    assert len(measurements)==len(runs) and all(len(vals)==32 for vals in measurements)
    slopes={name:[] for name in names}
    pos=len(names)
    for order in experiment_order:
        timings={}
        for mode,visits in order:
            timings[mode,visits]=median(measurements[pos])
            pos+=1
        for mode,name in enumerate(names):
            slopes[name].append((timings[mode,high]-timings[mode,low])/(high-low))
    summary=[]
    for mode,(name,params) in enumerate(zip(names,parameters,strict=True)):
        columns=(0,)*5 if mode==5 else tuple(1<<(5+i) for i in range(5))
        words=BitMap(10,columns,3).then(swizzle_map(10,*params))
        vals=sorted(slopes[name])
        summary.append({"mode":name,"predicted_distinct_words_per_bank":warp_read_degree(words)["distinct_words_per_active_bank"],
                        "median_cycles_per_dependent_load":median(vals),"min":vals[0],"max":vals[-1],
                        "paired_slopes":slopes[name]})
    return {"gpu":result.stderr.strip(),"cutlass":commit,"flags":flags,"seed":seed,"rounds":rounds,
            "visits":[low,high],"warmup_launches":len(names),"blocks_per_launch":32,
            "measured_launches":len(runs)-len(names),"source_sha256":sha256(source.read_bytes()).hexdigest(),
            "scope":"Clock64 slope over a dependent scalar 32-bit shared-load loop, including loop overhead.",
            "summary":summary}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cutlass",type=Path,default=Path(".tools/cutlass"))
    p.add_argument("--nvcc",default="nvcc")
    p.add_argument("--arch",default="sm_120")
    p.add_argument("--seed",type=int,default=9307)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=experiment(a.cutlass,a.nvcc,a.arch,a.seed)
    if a.output: a.output.write_text(json.dumps(result,indent=2)+"\n")
    for item in result["summary"]: print(item["mode"],item["predicted_distinct_words_per_bank"],
                                         item["median_cycles_per_dependent_load"])
