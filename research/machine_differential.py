"""Compare symbolic machine operations, concrete replay, and an actual GPU.

Fault classification in the third implementation uses host compiler checked
arithmetic. Only C++-defined cases reach the corresponding device expression.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
import subprocess
import tempfile

import z3

from layoutlab.machine import Encoder
from layoutlab.machine_oracle import ArithmeticFault, execute


TYPES = ("i32","u32","i64","u64")
OPS = ("add","sub","mul","div","rem")
FAULTS = ("defined","signed arithmetic overflow","zero divisor","unrepresentable quotient")
SOURCE = Path(__file__).parent / "cuda" / "arithmetic_probe.cu"


def samples(dtype,rng):
    bits = int(dtype[1:])
    limit = 2**bits
    sign = limit//2
    values = {0,1,2,3,31,32,33,sign-1,sign,sign+1,limit-3,limit-2,limit-1}
    values.update({2**(bits//2)-1,2**(bits//2),2**(bits//2)+1})
    pairs=list(product(sorted(values),repeat=2))
    pairs.extend((rng.randrange(limit),rng.randrange(limit)) for _ in range(32))
    def decode(x):
        return x-limit if dtype[0]=="i" and x>=sign else x
    return [(decode(a),decode(b)) for a,b in pairs]


def compare(seed,nvcc,arch):
    rng = random.Random(seed)
    cases = []
    source_data = []
    templates = {}
    a_sym,b_sym = z3.Ints("test_a test_b")
    for tid,dtype in enumerate(TYPES):
        modulus = 2**int(dtype[1:])
        for oid,op in enumerate(OPS):
            prg={"instructions":[
                 {"op":"param","parameter":"a","type":dtype,"id":"a"},
                 {"op":"param","parameter":"b","type":dtype,"id":"b"},
                 {"op":op,"id":"answer","a":"a","b":"b"},
                 {"op":"const","type":"bool","value":True,"id":"live"}],
                 "element":"answer","live":"live"}
            enc = Encoder({"a":a_sym,"b":b_sym},[])
            _,out = enc.encode(prg)
            conditions = [(f.reason,z3.simplify(f.condition)) for f in enc.faults]
            conditions = [(r,c) for r,c in conditions if not z3.is_false(c)]
            templates[dtype,op] = prg,out,conditions
            for a,b in samples(dtype,rng):
                cases.append((dtype,op,a,b,modulus))
                source_data.append(f"{tid} {oid} {a%modulus} {b%modulus}\n")
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td)/"probe"
        flags=["-std=c++17",f"-arch={arch}","-O2","-ccbin","/usr/bin/g++"]
        subprocess.run([nvcc,*flags,str(SOURCE),"-o",str(exe)],check=True)
        proc=subprocess.run([str(exe)],input="".join(source_data),text=True,capture_output=True,check=True)
    tally = Counter()
    by_type = {}
    for (dtype,op,a,b,modulus),line in zip(cases,proc.stdout.splitlines(),strict=True):
        fault_id,bits = map(int,line.split())
        expected = (FAULTS[fault_id],None if fault_id else bits)
        prg,out,conditions=templates[dtype,op]
        bindings=((a_sym,z3.IntVal(a)),(b_sym,z3.IntVal(b)))
        def at(term): return z3.simplify(z3.substitute(term,*bindings))
        reason=next((name for name,cond in conditions if z3.is_true(at(cond))),"defined")
        symbolic=(reason,at(out).as_long()%modulus if reason=="defined" else None)
        try:
            concrete=("defined",execute(prg,{"a":a,"b":b},[])%modulus)
        except ArithmeticFault as fault:
            concrete=(fault.reason,None)
        if symbolic!=expected or concrete!=expected:
            raise AssertionError((dtype,op,a,b,"native",expected,"symbolic",symbolic,"concrete",concrete))
        tally[reason]+=1
        by_type.setdefault(dtype,Counter())[reason]+=1
    version=subprocess.check_output([nvcc,"--version"],text=True).strip().splitlines()[-2:]
    return {"seed":seed,"cases":len(cases),"outcomes":dict(tally),"outcomes_by_type":by_type,
            "gpu":proc.stderr.strip(),"nvcc":version,"compiler_flags":flags,
            "source_sha256":sha256(SOURCE.read_bytes()).hexdigest(),
            "input_sha256":sha256("".join(source_data).encode()).hexdigest()}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--nvcc",default="nvcc")
    p.add_argument("--arch",default="sm_120")
    p.add_argument("--seed",type=int,default=5501)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    data=json.dumps(compare(args.seed,args.nvcc,args.arch),indent=2)+"\n"
    if args.output: args.output.write_text(data)
    print(data,end="")
