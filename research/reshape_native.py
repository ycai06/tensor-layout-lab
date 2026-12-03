"""Compare address-preserving reshape feasibility with NumPy and actual PyTorch views."""
import argparse
from collections import Counter
import json
from math import prod
from pathlib import Path
import random
import numpy as np
import torch

from layoutlab.reshape_oracle import enumerate_reshape
from research.reshape_cases import generate


def audit(seed,count,gpu):
    rng=random.Random(seed)
    stats=Counter()
    for _ in range(count):
        spec=generate(rng)
        src=spec["source"]
        shape,strides=src["shape"],src["strides"]
        target=tuple(spec["target_shape"])
        order=spec["order"]
        valid=enumerate_reshape(spec,{})
        # Shift all real element addresses into a backing allocation; a constant
        # shift preserves feasibility and every address difference.
        low=sum(min(0,(d-1)*s) for d,s in zip(shape,strides)) if prod(shape) else 0
        high=sum(max(0,(d-1)*s) for d,s in zip(shape,strides)) if prod(shape) else 0
        offset=8-low
        host=np.arange(17+high-low,dtype=np.int64)
        x=np.ndarray(shape,dtype=host.dtype,buffer=host,offset=8*offset,strides=tuple(8*s for s in strides))
        try:
            y=np.reshape(x,target,order=order,copy=False)
        except ValueError:
            y=None
        if (y is not None)!=valid["possible"]: raise AssertionError(("numpy",spec,valid))
        stats["numpy_views" if y is not None else "numpy_rejections"]+=1
        if y is not None and y.size:
            if not np.shares_memory(host,y) or x.ctypes.data!=y.ctypes.data: raise AssertionError("NumPy storage")
            actual=[s//8 for s in y.strides]
            if any(d>1 and a!=b for a,b,d in zip(actual,valid["strides"],target)): raise AssertionError("NumPy strides")
            if not np.array_equal(np.ravel(x,order=order),np.ravel(y,order=order)): raise AssertionError("NumPy values")
            stats["numpy_values"]+=int(y.size)
        if order!="C" or any(s<0 for s in strides): continue
        for device in (["cpu","cuda"] if gpu else ["cpu"]):
            tensor=torch.from_numpy(host).to(device)
            old=tensor.as_strided(tuple(shape),tuple(strides),offset)
            try:
                reshaped=old.view(target)
            except RuntimeError:
                reshaped=None
            if (reshaped is not None)!=valid["possible"]: raise AssertionError((device,spec,valid))
            stats[device+("_views" if reshaped is not None else "_rejections")]+=1
            if reshaped is not None:
                if tensor.untyped_storage().data_ptr()!=reshaped.untyped_storage().data_ptr(): raise AssertionError("Torch storage")
                if reshaped.numel():
                    if reshaped.storage_offset()!=offset or any(d>1 and a!=b for a,b,d in zip(reshaped.stride(),valid["strides"],target)):
                        raise AssertionError("Torch address layout")
                    if not np.array_equal(reshaped.cpu().numpy(),y): raise AssertionError("Torch values")
                    stats[device+"_values"]+=reshaped.numel()
    return dict(seed=seed,cases=count,numpy=np.__version__,torch=torch.__version__,
                gpu=torch.cuda.get_device_name(0) if gpu else None,counts=dict(stats))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=10319)
    p.add_argument("--count",type=int,default=5000)
    p.add_argument("--cuda",action="store_true")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    txt=json.dumps(audit(a.seed,a.count,a.cuda),indent=2)+"\n"
    if a.output: a.output.write_text(txt)
    print(txt,end="")
