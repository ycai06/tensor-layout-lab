"""Run archived optimal transcripts on complete physical NVIDIA warps."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
import tempfile

from layoutlab.shuffle import replay_schedule
from layoutlab.shufflecert import parse,replay


def packet(w,rounds,batches,rng,relay=False):
    if not replay_schedule(w,rounds,relay): raise ValueError("Invalid shuffle schedule")
    n=w.lanes
    if n>32: raise ValueError("Hardware probe supports up to 32 lanes")
    regs=max(1,max(map(len,w.source)))
    out=max(1,max(map(len,w.destination)))
    if max(regs,out,len(rounds))>32: raise ValueError("Probe supports up to 32 registers or rounds")
    offered=[]
    readers=[]
    produced=[list(row) for row in w.source]
    for step in rounds:
        for lane in range(32):
            v=step["offers"][lane] if lane<n else None
            src=step["reads"][lane] if lane<n else None
            if v is None: offered.append(-1)
            else:
                pos=produced[lane].index(v)
                offered.append(pos if pos<len(w.source[lane]) else regs+pos-len(w.source[lane]))
            readers.append(lane if src is None else src)
            if lane<n: produced[lane].append(None if src is None else step["offers"][src])
    selector=[]
    for lane in range(32):
        wants=w.destination[lane] if lane<n else ()
        for i in range(out):
            if i>=len(wants): selector.append(-1); continue
            pos=produced[lane].index(wants[i])
            if pos>=len(w.source[lane]): pos+=regs-len(w.source[lane])
            selector.append(pos)
    src=[];expected=[]
    labels=sorted(set().union(*w.source))
    for _ in range(batches):
        values=dict(zip(labels,rng.sample(range(1<<32),len(labels))))
        for lane in range(32):
            have=w.source[lane] if lane<n else ()
            want=w.destination[lane] if lane<n else ()
            src.extend([values[v] for v in have]+[0]*(regs-len(have)))
            expected.extend([values[v] for v in want]+[0]*(out-len(want)))
    fields=[batches,regs,out,len(rounds),*offered,*readers,*selector,*src]
    return " ".join(map(str,fields))+"\n",expected


def run(base,nvcc,arch,seed):
    rng=random.Random(seed)
    inputs=[]
    checks=[]
    for directory in sorted(base.iterdir()):
        if not directory.is_dir(): continue
        summary=replay(directory)
        if summary["status"]!="optimal" or not summary["verified"]: raise ValueError(f"Unverified {directory}")
        spec=json.loads((directory/"spec.json").read_text())
        w=parse(spec)
        rounds=json.loads((directory/"result.json").read_text())["schedule"]
        data,expected=packet(w,rounds,17,rng,spec.get("model")=="relay")
        inputs.append(data)
        checks.append((directory.name,summary["upper"],sum(map(len,w.destination))*17,expected))
    source=Path(__file__).parent / "cuda" / "shuffle_executor.cu"
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"shuffles"
        flags=["-std=c++17","-O2",f"-arch={arch}","-ccbin","/usr/bin/g++"]
        subprocess.run([nvcc,*flags,str(source),"-o",str(exe)],check=True)
        proc=subprocess.run([str(exe)],input="".join(inputs),text=True,capture_output=True,check=True)
    rows=[]
    for (name,k,n,expected),line in zip(checks,proc.stdout.splitlines(),strict=True):
        if list(map(int,line.split()))!=expected: raise AssertionError(f"Device output mismatch in {name}")
        rows.append({"case":name,"rounds":k,"checked_requested_words":n})
    return {"gpu":proc.stderr.strip(),"seed":seed,"batches":17,"flags":flags,
            "cases":rows,"source_sha256":sha256(source.read_bytes()).hexdigest()}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--base",type=Path,default=Path("reports/warp"))
    p.add_argument("--nvcc",default="nvcc")
    p.add_argument("--arch",default="sm_120")
    p.add_argument("--seed",type=int,default=9018)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=json.dumps(run(a.base,a.nvcc,a.arch,a.seed),indent=2)+"\n"
    if a.output: a.output.write_text(result)
    print(result,end="")
