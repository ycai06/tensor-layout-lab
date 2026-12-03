"""Generate small valid transform chains and compare every logical cell.

The oracle uses a forward sparse table. The implementation under test calculates
a reverse index map. Properties additionally exercise the solver, including
the exact counterexample coordinates when a query fails.
"""
import argparse
from collections import Counter
from itertools import product
import json
from math import prod
from pathlib import Path
import random
import z3

from layoutlab.point import PointView
from layoutlab.layout import compile_layout
from layoutlab.oracle import enumerate_view,check_point,replay_refutation
from layoutlab.verify import verify


def case(rng):
    rank=rng.randint(1,3)
    shape=[rng.randint(1,5) for _ in range(rank)]
    view={"shape":shape.copy(),"strides":[rng.randint(-5,9) for _ in shape],
          "offset":rng.randint(-5,5),"ops":[]}
    for _ in range(rng.randrange(2,9)):
        a=rng.randrange(len(shape))
        choices=["slice","pad","permute"]
        if len(shape)<5: choices+=["tile"]
        if len(shape)>1: choices+=["merge"]
        if shape[a]==1: choices+=["broadcast"]
        if len(shape)>1 and shape[a]%2==0: choices+=["swizzle"]
        kind=rng.choice(choices)
        if kind=="slice":
            start=rng.randrange(shape[a])
            step=rng.choice([-3,-2,-1,1,2,3])
            room=(shape[a]-1-start) if step>0 else start
            count=rng.randint(1,1+room//abs(step))
            op=dict(op=kind,axis=a,start=start,step=step,count=count)
            shape[a]=count
        elif kind=="pad":
            l,r=rng.randrange(3),rng.randrange(3)
            op=dict(op=kind,axis=a,left=l,right=r)
            shape[a]+=l+r
        elif kind=="permute":
            order=list(range(len(shape)))
            rng.shuffle(order)
            op=dict(op=kind,order=order)
            shape=[shape[j] for j in order]
        elif kind=="tile":
            n=rng.randint(1,5)
            op=dict(op=kind,axis=a,size=n)
            shape[a:a+1]=[(shape[a]+n-1)//n,n]
        elif kind=="merge":
            a=rng.randrange(len(shape)-1)
            op=dict(op=kind,axis=a)
            shape[a:a+2]=[shape[a]*shape[a+1]]
        elif kind=="broadcast":
            n=rng.randint(1,4)
            op=dict(op=kind,axis=a,size=n)
            shape[a]=n
        else:
            src=rng.choice([i for i in range(len(shape)) if i!=a])
            bits=rng.randint(1,(shape[a]&-shape[a]).bit_length()-1)
            op=dict(op=kind,axis=a,source=src,bits=bits)
        if prod(shape)>256: break
        view["ops"].append(op)
    return view


def compare_cells(view):
    tbl=enumerate_view(view,{})
    sym=compile_layout(view,{})
    point=PointView(view,{})
    assert point.shape==tbl.shape
    def constant(value):
        return z3.simplify(value).as_long()
    assert tuple(constant(n) for n in sym.shape)==tbl.shape
    for index in product(*(range(n) for n in tbl.shape)):
        live,addr=sym.index(tuple(map(z3.IntVal,index)))
        actual=None if z3.is_false(live) else (sym.storage,constant(addr))
        assert actual==point.read(index)==tbl.cells.get(index),(index,actual,tbl.cells.get(index))
    return prod(tbl.shape),len(tbl.cells)


def campaign(seed,count):
    rng=random.Random(seed)
    counts=Counter()
    ops=Counter()
    outcomes=Counter()
    for i in range(count):
        v=case(rng)
        try:
            cells,live=compare_cells(v)
            counts.update(cases=1,cells=cells,live=live,masked=cells-live)
            ops.update(o["op"] for o in v["ops"])
            w=dict(v,offset=v["offset"] + 1)
            specs=[
                {"check":"in_bounds","layout":v,"capacity":rng.randint(0,32)},
                {"check":"injective","layout":v},
                {"check":"equivalent","left":v,"right":w}]
            for spec in specs:
                truth=check_point(spec,{})
                result=verify(spec)
                assert result.status==("proved" if truth else "refuted"),(result.status,truth)
                if not truth: assert replay_refutation(spec,result.witness)
                outcomes[spec["check"]+"."+result.status]+=1
        except Exception as exc:
            raise RuntimeError(f"seed={seed},case={i},view={json.dumps(v)}") from exc
    return dict(seed=seed,counts=dict(counts),operations=dict(ops),outcomes=dict(outcomes))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=4729)
    p.add_argument("--count",type=int,default=200)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    result=json.dumps(campaign(a.seed,a.count),indent=2)+"\n"
    if a.output: a.output.write_text(result)
    print(result,end="")
