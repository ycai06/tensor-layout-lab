"""Compare a polyhedral polynomial identity checker to finite interpolation grids.

Each unbounded domain is constructed from explicit integer generators.
The reference evaluates the unexpanded expression on the generators' degree
grid. Bounded reference cases enumerate the box with plain integer predicates.
"""
import argparse
from collections import Counter
from itertools import product
import json
from math import prod
import random

import islpy as isl
from layoutlab.poly_identity import point_values, violation_set
from layoutlab.polynomial import Poly


def affine(coeff, x):
    return coeff[0]+sum(c*v for c,v in zip(coeff[1:],x,strict=True))


def polynomial(factors, extra):
    result = Poly.constant(1)
    for coeff in factors:
        factor = Poly.constant(coeff[0])
        for i,c in enumerate(coeff[1:]):
            factor += Poly.variable(i).scale(c)
        result *= factor
    return result + Poly.constant(extra)


def audit_case(domain, factors, extra, points, counters):
    def f(x):
        return prod(affine(a,x) for a in factors)+extra

    nonzero = False
    for x in points:
        counters["reference_evaluations"] += 1
        if f(x): nonzero = True
    poly = polynomial(factors,extra)
    result = violation_set(domain,poly)
    if (result is not None) != nonzero:
        raise AssertionError((str(domain),factors,extra,str(result),nonzero))
    counters["refuted" if nonzero else "proved"] += 1
    if nonzero:
        point = result.sample_point()
        if not f(point_values(point)) or not isl.Set.from_point(point).is_subset(domain):
            raise AssertionError(("bad witness",str(domain),point_values(point)))


def bounded(rng, counters):
    rank = rng.randint(1,3)
    n = rng.randint(2,5)
    names = [f"x{i}" for i in range(rank)]
    coeff = [rng.randint(-2,2) for _ in names]
    modulus = rng.randint(2,5)
    remainder = rng.randrange(modulus)
    lo,hi = sorted(rng.sample(range(-5,6),2))
    expr = "+".join(f"({c} * {v})" for c,v in zip(coeff,names,strict=True))
    conditions = [f"{-n} <= {v} <= {n}" for v in names]
    conditions += [f"{lo} <= ({expr}) <= {hi}",f"({expr}) mod {modulus} = {remainder}"]
    domain = isl.Set("{ ["+",".join(names)+"] : "+" and ".join(conditions)+" }")
    values = [x for x in product(range(-n,n+1),repeat=rank)
              if lo <= affine([0,*coeff],x) <= hi and affine([0,*coeff],x)%modulus==remainder]
    if rng.randrange(2):
        roots = list(range(lo+((remainder-lo)%modulus),hi+1,modulus))
        factors = [[-v,*coeff] for v in roots]
        extra = int(rng.random()<0.2)
    else:
        factors = [[rng.randint(-3,3) for _ in range(rank+1)] for _ in range(rng.randint(1,4))]
        extra = rng.randint(-1,1)
    audit_case(domain,factors,extra,values,counters)
    counters["empty_domains"] += int(not values)


def generated(rng,counters):
    # The inverse coordinate x - weights.y has bounded values. All generator
    # directions lie in its nullspace, including generators of nonunit stride.
    k = rng.randint(1,3)
    weights = [rng.choice([-3,-2,-1,1,2,3]) for _ in range(k)]
    ys = [f"y{j}" for j in range(k)]
    names = ["x",*ys]
    coeff = [1,*[-w for w in weights]]
    low = rng.randint(-5,4)
    width = rng.randint(1,4)
    stride = rng.randint(1,3)
    labels = list(range(low,low+width*stride,stride))
    shifts = [rng.randint(-3,3) for _ in ys]
    steps = [rng.randint(1,4) for _ in ys]
    delta = "x - ("+" + ".join(f"({w} * {y})" for w,y in zip(weights,ys,strict=True))+")"
    conditions = [f"{low} <= ({delta}) <= {labels[-1]}",f"(({delta})-({low})) mod {stride} = 0"]
    for y,start,step in zip(ys,shifts,steps,strict=True):
        conditions += [f"{y} >= {start}",f"({y}-({start})) mod {step} = 0"]
    domain = isl.Set("{ ["+",".join(names)+"] : "+" and ".join(conditions)+" }")
    roots = labels[:]
    if rng.randrange(2): roots.pop(rng.randrange(len(roots)))
    factors = [[-v,*coeff] for v in roots]
    if rng.randrange(2):
        factors.append([rng.randint(-2,2) for _ in range(k+2)])
    extra = int(rng.random() < 0.1)
    # The degree in each free generator is at most the number of factors.
    # Integer evaluations on 0..degree along every generator decide identity.
    def reference():
        for d in labels:
            for t in product(range(len(factors)+1),repeat=k):
                y = tuple(s+h*j for s,h,j in zip(shifts,steps,t,strict=True))
                yield (d+sum(w*j for w,j in zip(weights,y,strict=True)),*y)
    audit_case(domain,factors,extra,reference(),counters)


def audit(seed, count):
    rng = random.Random(seed)
    result = {}
    for family in (bounded,generated):
        counters = Counter()
        for _ in range(count): family(rng,counters)
        result[family.__name__] = dict(counters)
    return dict(seed=seed,cases_per_family=count,families=result)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=42503)
    p.add_argument("--count",type=int,default=250)
    options=p.parse_args()
    print(json.dumps(audit(options.seed,options.count),indent=2))
