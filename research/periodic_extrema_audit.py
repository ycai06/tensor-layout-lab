"""Cross-check residue corners, cardinality and a huge signed-stride case."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
from layoutlab.oracle import enumerate_view
from layoutlab.periodic_extrema import extrema


def audit(seed,count):
    rng=random.Random(seed);stats=Counter()
    for i in range(count):
        h,w=rng.randint(1,12),rng.randint(1,12)
        p,q=rng.randint(1,6),rng.randint(1,6)
        mask=["<=",["mod",["+",["idx",0],rng.randrange(-3,4)],p],
              ["mod",["+",["idx",1],rng.randrange(-3,4)],q]]
        if i%9==0:mask=False
        ops=[{"op":"mask","predicate":mask}]
        periods=[p,q]
        if i%2:
            ops.append({"op":"permute","order":[1,0]});periods.reverse()
        v={"shape":[h,w],"strides":[rng.randrange(-9,10),rng.randrange(-9,10)],"offset":rng.randrange(-8,9),"ops":ops}
        if i%4==1:periods=[1,1]
        table=enumerate_view(v,{})
        correct=all((table.read((x,y)) is None)==(table.read((x%periods[0],y%periods[1])) is None)
                    for x in range(table.shape[0]) for y in range(table.shape[1]))
        actual,_=extrema(v,{},periods)
        if correct!=(actual["status"]=="exact"):raise AssertionError((v,actual))
        stats["cases"]+=1;stats["logical_cells"]+=h*w
        if not correct:
            stats["bad_period"]+=1;continue
        cells=[n for _,n in table.cells.values()]
        for key,fn in (("minimum",min),("maximum",max)):
            result=actual[key]
            if cells:
                if result["address"]!=fn(cells) or table.read(result["index"])[1]!=result["address"]:
                    raise AssertionError((v,actual))
            elif result is not None:raise AssertionError(actual)
        if len(cells)!=actual["live_cells"]:raise AssertionError(actual)
        stats["exact"]+=1
        if not cells:stats["empty"]+=1
    giant=10**45
    v={"shape":[giant,giant],"strides":[-giant,2],"offset":3,"ops":[
        {"op":"mask","predicate":["and",["=",["mod",["idx",0],4],1],["=",["mod",["idx",1],5],2]]}]}
    result,_=extrema(v,{},[4,5])
    if result["minimum"]!={"index":[giant-3,2],"address":3-giant*(giant-3)+4}:raise AssertionError(result)
    if result["maximum"]!={"index":[1,giant-3],"address":3-giant+2*(giant-3)}:raise AssertionError(result)
    if result["live_cells"]!=giant*giant//20:raise AssertionError(result)
    return {"seed":seed,"counts":dict(stats),"huge":result}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--count",type=int,default=500)
    p.add_argument("--seed",type=int,default=672431);p.add_argument("--output",type=Path)
    a=p.parse_args();r=audit(a.seed,a.count)
    if a.output:a.output.write_text(json.dumps(r,indent=2)+"\n")
    print(r["counts"])
