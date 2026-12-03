"""Archive representative obligations and independently replay each package."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from layoutlab.evidence import save
from layoutlab.replay import ReplayError,replay
from layoutlab.verify import verify
from research.index_width import masked
from research.kernel_launch import gelu,norm_gradient


def cases():
    qkv=json.loads(Path("examples/qkv-correct.json").read_text())
    op={"op":"swizzle","axis":1,"source":0,"bits":3}
    swizzle={"shape":[7,16],"ops":[op,op]}
    reverse={"shape":["N"],"strides":[-1],"offset":["-","N",1]}
    return {"gelu-grid":gelu(2**31-256),"gelu-overflow":gelu(2**31-1),
            "gelu-mask":gelu(2**31-256,omit_tail=True),"norm-grid":norm_gradient(),
            "masked-eager":masked(False),"qkv":qkv,
            "xor-twice":{"check":"equivalent","left":swizzle,"right":{"shape":[7,16]}},
            "xor-once":{"check":"equivalent","left":dict(swizzle,ops=[op]),"right":{"shape":[7,16]}},
            "alias":{"check":"injective","layout":{"shape":[2,3],"strides":[2,1]}},
            "reverse":{"check":"in_bounds","parameters":{"N":[1,None]},"capacity":"N","layout":reverse},
            "invalid-instance":{"check":"injective","parameters":{"N":[0,5]},"layout":reverse},
            "empty-restriction":{"check":"in_bounds","capacity":1,"layout":{"shape":[1]},
                                 "parameters":{"N":[1,5]},"where":[["<","N",1]]}}


def audit(directory,cvc5,timeout_ms):
    rows={}
    counts=Counter()
    for tag,spec in cases().items():
        dest=directory/tag
        if not dest.exists():
            save(dest,spec,verify(spec,timeout_ms),timeout_ms)
        elif json.loads((dest/"spec.json").read_text())!=spec:
            raise ValueError(f"Different specification already saved for {tag}")
        try:
            result = replay(dest,timeout_ms,cvc5)
        except ReplayError as e:
            result={"replay":"failed","reason":str(e)}
        rows[tag]=result
        counts[result["replay"]]+=1
    version=subprocess.check_output([cvc5,"--version"],text=True).splitlines()[0]
    return {"secondary_version":version,"timeout_ms":timeout_ms,"package_counts":dict(counts),"packages":rows}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--cvc5",default="scripts/cvc5")
    p.add_argument("--timeout-ms",type=int,default=2000)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=audit(a.directory,a.cvc5,a.timeout_ms)
    if a.output: a.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:(v["replay"],v.get("reason","")) for k,v in result["packages"].items()},indent=2))
