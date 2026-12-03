"""Check sparse periodic collision decisions with ISL's exact integer relations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random

import islpy as isl

from research.periodic_alias import decide


def relation(ctx, shape, strides, periods, residues, offset=0):
    rows, cols = shape
    a, b = strides
    p, q = periods
    mask = " or ".join(f"(i mod {p} = {r} and j mod {q} = {s})" for r,s in residues) or "false"
    text = (f"{{ [i,j] -> [z] : 0 <= i < {rows} and 0 <= j < {cols} "
            f"and z = {offset} + {a}i + {b}j and ({mask}) }}")
    return isl.Map.read_from_str(ctx,text)


def check(spec, stats):
    answer = decide(**spec)
    ctx = isl.Context()
    ctx.set_max_operations(150000)
    try:
        mapping = relation(ctx,**spec)
        injective = mapping.is_injective()
        if answer["status"] != ("injective" if injective else "alias"):
            raise AssertionError((spec,answer,injective))
        if not injective:
            if answer["first"] == answer["second"]:
                raise AssertionError(("repeated coordinate", answer))
            for r,s in (answer["first"], answer["second"]):
                point = isl.Set.read_from_str(ctx,f"{{ [{r},{s}] }}")
                expected = isl.Set.read_from_str(ctx,f'{{ [{answer["address"]}] }}')
                if not mapping.intersect_domain(point).range().is_equal(expected):
                    raise AssertionError(("non-replaying ISL witness", spec, answer))
    except isl.Error as err:
        if "maximal number of operations exceeded" not in str(err):
            raise
        stats["isl_quota"] += 1
        return
    stats["confirmed_" + answer["status"]] += 1


def audit(seed, count):
    reference = Path(__file__).resolve().parents[1] / "reports/periodic-alias.json"
    boundaries = {}
    for name, item in json.loads(reference.read_text())["huge"].items():
        stats = Counter()
        check(item["spec"],stats)
        if list(stats)!=["confirmed_"+item["result"]["status"]]:
            raise AssertionError((name,stats))
        boundaries[name] = dict(stats)
    rng = random.Random(seed)
    families = {}
    for i in range(count):
        if i % 3 == 0:
            label = "large_periods"
            p = 10**rng.randint(4,28) + rng.randrange(1,30)
            q = p + rng.randrange(1,8)
            periods = [p,q]
            shape = [(p*q + rng.randint(-20,20))*rng.randint(1,4) for _ in periods]
            strides = [rng.choice([-2,-1,1,2]) for _ in periods]
        elif i % 3 == 1:
            label = "large_strides"
            periods = [rng.randint(2,11) for _ in range(2)]
            n = 10**rng.randint(14,38)
            shape = [n//rng.randint(1,15), n*rng.randint(1,10)]
            strides = [rng.choice((-1,1))*(n+rng.randint(-5,5)), rng.choice((-2,-1,0,1,2))]
        else:
            label = "uneven_edges"
            periods = [rng.randint(2,20) for _ in range(2)]
            shape = [rng.randint(1,17),10**rng.randint(15,36)]
            strides = [rng.randint(-45,45) for _ in periods]
        residues = sorted({tuple(rng.randrange(p) for p in periods)
                           for _ in range(rng.randint(0,7))})
        spec = {"shape":shape,"strides":strides,"periods":periods,"residues":residues,"offset":-271}
        check(spec,families.setdefault(label,Counter()))
    return {"seed":seed,"cases":count,"islpy":isl.__version__,"isl_max_operations":150000,
            "huge_boundary_cases":boundaries,"families":families}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed",type=int,default=229457)
    p.add_argument("--count",type=int,default=360)
    p.add_argument("--output",type=Path)
    args=p.parse_args();result=audit(args.seed,args.count)
    if args.output:
        with args.output.open("x") as f:f.write(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
