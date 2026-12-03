"""Compare exact nonnegative-combination discovery with Z3 rational linear feasibility."""
import argparse
from collections import Counter
from fractions import Fraction
import json
import random
import z3
from layoutlab.conic import coefficients


def audit(seed,count):
    rng=random.Random(seed)
    totals=Counter()
    for case in range(count):
        n,m=rng.randint(1,12),rng.randint(1,7)
        columns=[]
        for _ in range(n):
            integers=[rng.randint(-4,4) if rng.random()<0.65 else 0 for _ in range(m)]
            columns.append({(i,):v for i,v in enumerate(integers) if v})
        if case%2==0:
            solution=[Fraction(rng.randrange(5),rng.randint(1,5)) for _ in range(n)]
            target={(i,):sum(w*c.get((i,),0) for w,c in zip(solution,columns,strict=True)) for i in range(m)}
        else: target={(i,):rng.randint(-8,8) for i in range(m)}
        target={i:c for i,c in target.items() if c}
        xs=[z3.Real(f"w{j}") for j in range(n)]
        solver=z3.SolverFor("QF_LRA")
        solver.add(*(x>=0 for x in xs))
        for i in range(m):
            row=sum((x*c.get((i,),0) for x,c in zip(xs,columns,strict=True)),z3.RealVal(0))
            solver.add(row==z3.RealVal(str(target.get((i,),0))))
        result=solver.check()
        vals=coefficients(target,columns)
        if result not in (z3.sat,z3.unsat) or (result==z3.sat)!=(vals is not None):
            raise AssertionError((case,columns,target,result,vals))
        totals[str(result)]+=1
        if vals is not None:
            assert all(w>=0 for w in vals)
            assert all(sum(w*c.get((i,),0) for w,c in zip(vals,columns,strict=True))==target.get((i,),0)
                       for i in range(m))
    return dict(seed=seed,systems=count,agreements=dict(totals))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=90132)
    p.add_argument("--count",type=int,default=500)
    args=p.parse_args()
    print(json.dumps(audit(args.seed,args.count),indent=2))
