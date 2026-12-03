"""JIT the archived PTX with the CUDA driver and check entire input and output allocations."""
import argparse
from array import array
from collections import Counter
from contextlib import contextmanager
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path
import random


class Driver:
    def __init__(self):
        self.lib = C.CDLL("libcuda.so.1")
        ptr,u32,u64,size = C.c_void_p,C.c_uint,C.c_ulonglong,C.c_size_t
        ptr_to = C.POINTER
        signatures = {
            "cuInit":[u32], "cuDriverGetVersion":[ptr_to(C.c_int)], "cuDeviceGet":[ptr_to(C.c_int),C.c_int],
            "cuDeviceGetName":[C.c_char_p,C.c_int,C.c_int],
            "cuDevicePrimaryCtxRetain":[ptr_to(ptr),C.c_int], "cuDevicePrimaryCtxRelease_v2":[C.c_int],
            "cuCtxPushCurrent_v2":[ptr], "cuCtxPopCurrent_v2":[ptr_to(ptr)],
            "cuModuleLoadData":[ptr_to(ptr),ptr], "cuModuleUnload":[ptr],
            "cuModuleGetFunction":[ptr_to(ptr),ptr,C.c_char_p],
            "cuMemAlloc_v2":[ptr_to(u64),size], "cuMemFree_v2":[u64],
            "cuMemcpyHtoD_v2":[u64,ptr,size], "cuMemcpyDtoH_v2":[ptr,u64,size],
            "cuLaunchKernel":[ptr,u32,u32,u32,u32,u32,u32,u32,ptr,ptr_to(ptr),ptr_to(ptr)],
            "cuCtxSynchronize":[], "cuGetErrorString":[C.c_int,ptr_to(C.c_char_p)],
        }
        for name,types in signatures.items():
            getattr(self.lib,name).argtypes=types
            getattr(self.lib,name).restype=C.c_int

    def call(self,name,*args):
        rc=getattr(self.lib,name)(*args)
        if rc:
            message=C.c_char_p()
            self.lib.cuGetErrorString(rc,C.byref(message))
            raise RuntimeError(f"{name} failed ({rc}): {message.value}")

    @contextmanager
    def module(self,text):
        self.call("cuInit",0)
        dev=C.c_int()
        self.call("cuDeviceGet",C.byref(dev),0)
        context=C.c_void_p()
        self.call("cuDevicePrimaryCtxRetain",C.byref(context),dev)
        try:
            self.call("cuCtxPushCurrent_v2",context)
            try:
                module=C.c_void_p()
                self.call("cuModuleLoadData",C.byref(module),C.c_char_p(text))
                try:
                    yield module
                finally:
                    self.call("cuModuleUnload",module)
            finally:
                popped=C.c_void_p()
                self.call("cuCtxPopCurrent_v2",C.byref(popped))
        finally:
            self.call("cuDevicePrimaryCtxRelease_v2",dev)

    @contextmanager
    def upload(self,words):
        host=(C.c_uint32*len(words)).from_buffer(words)
        ptr=C.c_ulonglong()
        size=C.sizeof(host)
        self.call("cuMemAlloc_v2",C.byref(ptr),size)
        try:
            self.call("cuMemcpyHtoD_v2",ptr,host,size)
            yield ptr.value
            self.call("cuMemcpyDtoH_v2",host,ptr,size)
        finally:
            self.call("cuMemFree_v2",ptr)

    def launch(self,module,name,src,dst,rows,cols,pitch,extra=()):
        extent = cols+2 if name=="column_halo" else (cols//4 if name=="copy_quads" else cols)
        values=[C.c_ulonglong(src),C.c_ulonglong(dst),*(C.c_uint32(n) for n in (rows,cols,pitch))]
        values.extend(C.c_ulonglong(v) for v in extra)
        self.dispatch(module,name,((extent+31)//32,(rows+3)//4,1),(32,4,1),values)

    def dispatch(self,module,name,grid,block,values):
        function=C.c_void_p()
        self.call("cuModuleGetFunction",C.byref(function),module,name.encode())
        argv=(C.c_void_p*len(values))(*(C.addressof(v) for v in values))
        self.call("cuLaunchKernel",function,*grid,*block,0,None,argv,None)
        self.call("cuCtxSynchronize")


def transfers(name,rows,cols,pitch):
    """Enumerate output words and their input word (None denotes the halo)."""
    for r in range(rows):
        if name=="transpose_causal":
            for c in range(max(0,min(cols,r+cols-rows+1))):
                yield c*rows+r, r*pitch+c
        elif name=="column_halo":
            for c in range(cols+2):
                yield r*(cols+2)+c, r*pitch+c-1 if 0<c<=cols else None
        else:
            for c in range(cols):
                source = (c^(r%8)) if name=="xor_gather" else c
                yield r*cols+c,r*pitch+source


def check(driver,module,name,rows,cols,pitch,counts,overrides=None):
    guard=16
    outsize=rows*(cols+2 if name=="column_halo" else cols)
    src=array("I", ((i*2654435761+12345)&0xffffffff for i in range(rows*pitch+2*guard)))
    for pos,val in (overrides or {}).items():
        src[guard+pos]=val
    dst=array("I", ((i*3266489917+321)&0xffffffff for i in range(outsize+2*guard)))
    before=src[:]
    expected=dst[:]
    for out,offset in transfers(name,rows,cols,pitch):
        expected[guard+out]=0xa5a5a5a5 if offset is None else src[guard+offset]
        counts["stored_words"]+=1
    with driver.upload(src) as s,driver.upload(dst) as d:
        driver.launch(module,name,s+4*guard,d+4*guard,rows,cols,pitch)
    if src!=before or dst!=expected:
        raise AssertionError((name,rows,cols,pitch,"allocation contents differed"))
    counts.update(launches=1,source_words_inspected=len(src)-2*guard,output_words_inspected=outsize,guard_words=4*guard)
    return dst[guard:-guard]


def audit(ptx,cases=None):
    driver=Driver()
    counts={}
    entries=("transpose_causal","xor_gather","column_halo","copy_quads")
    with driver.module(ptx) as mod:
        version=C.c_int()
        name=C.create_string_buffer(128)
        driver.call("cuDriverGetVersion",C.byref(version))
        driver.call("cuDeviceGetName",name,len(name),0)
        for entry in entries:
            counter=Counter()
            rng=random.Random(62017)
            shapes=[(r,c) for r in (1,3,4,5,8,17) for c in (1,4,7,8,31,32,33,63,65)]
            shapes.extend((rng.randint(1,48),rng.randint(1,257)) for _ in range(16))
            for rows,cols in shapes:
                if entry=="copy_quads":
                    cols=4*((cols+3)//4)
                pitch=cols+rng.randrange(0,13)
                align={"copy_quads":4,"xor_gather":8}.get(entry,1)
                pitch=align*((pitch+align-1)//align)
                check(driver,mod,entry,rows,cols,pitch,counter)
            counts[entry]=dict(counter)
        checked_controls=[]
        for case in cases or []:
            # Recreate the solver's observed input words and confirm the specific
            # differing output at the reported physical thread on the actual GPU.
            wit=case["witness"]
            v=wit["inputs"]
            expected,actual=(wit[k][0] for k in ("contract","ptx"))
            overrides={}
            for e in [*actual,*expected]:
                if e["kind"]=="read":
                    for i,word in enumerate(e["words"]):
                        pos=e["byte"]//4+i
                        if overrides.setdefault(pos,word)!=word:
                            raise AssertionError("Conflicting witness memory")
            counter=Counter()
            out=check(driver,mod,case["entry"],v["rows"],v["cols"],v["pitch"],counter,overrides)
            def result(events):
                stores=[e for e in events if e["kind"]=="write"]
                return {e["byte"]//4+i:word for e in stores for i,word in enumerate(e["words"])}
            gpu_rule,other=result(actual),result(expected)
            if gpu_rule and any(out[i]!=w for i,w in gpu_rule.items()):
                raise AssertionError("GPU disagrees with symbolic PTX witness")
            if not gpu_rule and other:
                # In these copy layouts each destination has a unique producer.
                if any(out[i]!=((i+16)*3266489917+321)&0xffffffff for i in other):
                    raise AssertionError("Masked GPU lane wrote a destination cell")
            if gpu_rule==other:
                raise AssertionError("Witness does not distinguish output contents")
            checked_controls.append(case["variant"])
    return dict(device=name.value.decode(),driver_version=version.value,ptx_sha256=sha256(ptx).hexdigest(),
                work=counts,hardware_replayed_controls=checked_controls)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ptx",type=Path)
    p.add_argument("--controls",type=Path)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    text=json.dumps(audit(a.ptx.read_bytes(),json.loads(a.controls.read_text()) if a.controls else None),indent=2)+"\n"
    if a.output: a.output.write_text(text)
    print(text,end="")
