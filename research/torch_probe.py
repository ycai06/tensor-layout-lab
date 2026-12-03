"""Cross-check the packed K view against actual PyTorch tensor storage offsets.

Run with the neighboring gpt-engine Python environment (PyTorch installed).
The independent concrete table requires only Python, so this process needs no Z3.
"""
import argparse
from itertools import product
import json
from pathlib import Path
import torch
from layoutlab.oracle import enumerate_view


def probe(device):
    root=Path(__file__).resolve().parents[1]
    spec=json.loads((root/"examples/qkv-correct.json").read_text())["left"]
    result=[]
    for b,t in ((1,1),(1,2),(2,17),(3,127)):
        h,d=4,32
        packed=torch.arange(b*t*3*h*d,dtype=torch.int64,device=device).view(b,t,3*h*d)
        key=packed.chunk(3,dim=-1)[1].reshape(b,t,h,d).transpose(1,2)
        assert key.untyped_storage().data_ptr()==packed.untyped_storage().data_ptr()
        table=enumerate_view(spec,{"B":b,"T":t},limit=b*t*3*h*d)
        assert tuple(key.shape)==table.shape
        expected=[table.cells[idx][1] for idx in product(*(range(n) for n in table.shape))]
        addresses=torch.tensor(expected,device=device).reshape(table.shape)
        torch.testing.assert_close(addresses,key,rtol=0,atol=0)
        # Copying the view preserves the loaded values but changes address
        # provenance. Check the two different claims separately.
        clone=key.contiguous()
        torch.testing.assert_close(addresses,clone,rtol=0,atol=0)
        result.append({"batch":b,"sequence":t,"cells":len(expected),"offset":key.storage_offset(),
                       "strides":list(key.stride()),"contiguous_made_copy":
                       clone.untyped_storage().data_ptr()!=packed.untyped_storage().data_ptr()})
    return {"device":str(device),"torch":str(torch.__version__),"cases":result}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--device",default="cuda")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    s=json.dumps(probe(a.device),indent=2)+"\n"
    if a.output: a.output.write_text(s)
    print(s,end="")
