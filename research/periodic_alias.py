"""Exact alias decision for a signed-stride rectangle with an explicit periodic mask."""
import argparse
from itertools import product
import json
from math import gcd
from pathlib import Path


def linear_congruence(step, change, period):
    """All step*k = change (mod period), represented by k = first (mod cycle)."""
    g = gcd(step, period)
    if change % g:
        return None
    cycle = period // g
    if cycle == 1:
        return 0, 1
    return (change // g) * pow(step // g, -1, cycle) % cycle, cycle


def first_multiplier(direction, start, end, periods):
    """Least positive line multiplier reaching end's residue from start."""
    terms = [linear_congruence(step, b-a, p) for step, a, b, p in
             zip(direction, start, end, periods, strict=True)]
    if None in terms:
        return None
    (u, m), (v, n) = terms
    # Combine k = u + m*t and k = v (mod n), including shared factors.
    tail = linear_congruence(m, v-u, n)
    if tail is None:
        return None
    t, cycle = tail
    k = (u + m*t) % (m*cycle)
    return k or m*cycle


def first_pair(shape, periods, start, shift):
    """First representative whose start and displaced end both fit the rectangle."""
    a = []
    for size, period, residue, delta in zip(shape, periods, start, shift, strict=True):
        low, high = max(0, -delta), min(size-1, size-1-delta)
        first = low + (residue-low) % period
        if first > high:
            return None
        a.append(first)
    return a, [x+d for x,d in zip(a,shift,strict=True)]


def pair_of_ints(value):
    return isinstance(value, (tuple,list)) and len(value)==2 and all(type(x) is int for x in value)


def decide(shape, strides, periods, residues, offset=0, pair_limit=1000000):
    if not all(map(pair_of_ints, (shape, strides, periods))) or min(*shape,*periods)<1:
        raise ValueError("Expected two positive extents and periods and two signed integer strides")
    if type(offset) is not int or type(pair_limit) is not int or pair_limit<1:
        raise ValueError("Expected an integer offset and positive work limit")
    live = set()
    for cell in residues:
        if not pair_of_ints(cell) or any(x<0 or x>=p for x,p in zip(cell,periods,strict=True)):
            raise ValueError("Mask representatives must be two in-period coordinates")
        if all(x<n for x,n in zip(cell,shape,strict=True)):
            live.add(tuple(cell))
    reps = sorted(live)
    examined = 0
    def answer(pair=None):
        if pair is None:
            return {"status":"injective", "pairs_examined":examined}
        a,b = pair
        address = offset + sum(x*s for x,s in zip(a,strides,strict=True))
        return {"status":"alias", "first":list(a), "second":list(b), "address":address,
                "pairs_examined":examined}
    g = gcd(*strides)
    if g==0:
        if len(reps)>1:
            return answer(reps[:2])
        if reps:
            for shift in ((periods[0],0), (0,periods[1])):
                pair = first_pair(shape,periods,reps[0],shift)
                if pair:
                    return answer(pair)
        return answer()
    direction = (strides[1]//g, -strides[0]//g)
    for start,end in product(reps,repeat=2):
        if examined==pair_limit:
            return {"status":"unknown", "reason":"residue-pair limit", "pairs_examined":examined}
        examined += 1
        k = first_multiplier(direction,start,end,periods)
        if k is not None:
            pair=first_pair(shape,periods,start,[k*d for d in direction])
            if pair:
                return answer(pair)
    return answer()


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path,help="JSON with shape, strides, periods and live residues")
    p.add_argument("--pair-limit",type=int,default=1000000)
    args=p.parse_args()
    try:
        spec = json.loads(args.spec.read_text())
        required = {"shape", "strides", "periods", "residues"}
        if not isinstance(spec, dict) or set(spec) not in (required, required | {"offset"}):
            raise ValueError("Expected shape, strides, periods, residues and an optional offset")
        if not isinstance(spec["residues"], list):
            raise ValueError("Expected a list of live residue pairs")
        result = decide(**spec, pair_limit=args.pair_limit)
    except (OSError, ValueError) as err:
        p.error(str(err))
    print(json.dumps(result,indent=2))
    raise SystemExit({"injective":0,"alias":1,"unknown":3}[result["status"]])
