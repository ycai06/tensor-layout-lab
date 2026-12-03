"""Exercise compiled asynchronous shared transpose schedules and partial vector zero fills."""
import argparse
from array import array
from collections import Counter
import ctypes as C
import json
from hashlib import sha256
from pathlib import Path
import re

from layoutlab.shared import verify_shared
from research.ptx_device import Driver
from research.shared_schedules import Tile,pipeline


def audit(ptx):
    driver=Driver()
    counts={}
    with driver.module(ptx) as module:
        gpu=C.create_string_buffer(128)
        driver.call("cuDeviceGetName",gpu,len(gpu),0)
        for name,h,w,v,s in (("split_scalar",8,8,1,2),("deferred_scalar",8,8,1,2),
                              ("split_vector",8,16,4,3),("deferred_vector",8,16,4,3)):
            mode=name.split("_")[0]
            counter=Counter()
            for tiles in (1,2,3,4,7,11):
                stride=tiles*h*w*v
                batch=3
                for valid in sorted({0,1,v,max(0,stride-1),max(0,stride-v-1),stride//2+1,stride}):
                    schedule=pipeline(Tile(h,w,v,1,2),tiles,s,mode,valid_words=valid)
                    verdict=verify_shared(schedule)
                    if verdict["status"]!="proved": raise AssertionError((name,verdict["status"]))
                    guard=16
                    src=array("I",((i*2654435761+17)&0xffffffff for i in range(batch*stride+2*guard)))
                    dst=array("I",[0xfeadfeed])*(batch*stride+2*guard)
                    expected=dst[:]
                    before=src[:]
                    for b in range(batch):
                        for tile in range(tiles):
                            for row in range(h):
                                for col in range(w):
                                    for lane in range(v):
                                        source=((tile*h+row)*w+col)*v+lane
                                        dest=((tile*w+col)*h+row)*v+lane
                                        base=guard+b*stride
                                        expected[base+dest]=before[base+source] if source<valid else 0
                    with driver.upload(src) as a,driver.upload(dst) as y:
                        args=[C.c_ulonglong(a+4*guard),C.c_ulonglong(y+4*guard),C.c_int(tiles),C.c_int(valid)]
                        driver.dispatch(module,name,(batch,1,1),(h*w,1,1),args)
                    if expected!=dst or src!=before: raise AssertionError((name,tiles,valid))
                    counter.update(launches=1,ctas=batch,copied=batch*valid,zero_filled=batch*(stride-valid),
                                   guard_words=4*guard,verified_read_words=verdict["read_words"])
            counts[name]=dict(counter)
    txt=ptx.decode()
    return dict(device=gpu.value.decode(),ptx_sha256=sha256(ptx).hexdigest(),entries=counts,
                static_ptx=dict(copies=len(re.findall(r"\bcp\.async\.ca\.shared\.global\s",txt)),
                                commits=txt.count("cp.async.commit_group;"),
                                waits=len(re.findall(r"cp\.async\.wait_group\s+[0-2];",txt)),
                                barriers=len(re.findall(r"bar\.sync\s+0;",txt))))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ptx",type=Path)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    text=json.dumps(audit(args.ptx.read_bytes()),indent=2)+"\n"
    if args.output: args.output.write_text(text)
    print(text,end="")
