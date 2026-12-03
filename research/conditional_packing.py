"""Certify unrestricted lower bounds after conditioning on a plane covering the origin."""
import argparse
import json
from pathlib import Path
from .modular_packing import supports, swizzle_samples


def weight_of(record, m, u, v):
    return sum(w for x,y,a,w in record["samples"] if (a-u*x-v*y)%m == 0)


def discover(bits, h, w, m, target):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    points = swizzle_samples(bits, h, w)
    subsets = sorted(supports(points, m))
    mat = np.zeros((len(subsets), len(points)))
    for i, group in enumerate(subsets):
        mat[i,list(group)] = 1
    sparse = csr_matrix(mat)
    anchors = [(u,v) for u in range(m) for v in range(m)]
    unseen = set(anchors)
    packs = []
    while unseen:
        u,v = min(unseen)
        remaining = [i for i,(x,y,a) in enumerate(points) if (a-u*x-v*y)%m]
        fit = linprog(-np.ones(len(remaining)), A_ub=sparse[:,remaining], b_ub=np.ones(len(subsets)), method="highs")
        if not fit.success:
            raise RuntimeError(fit.message)
        variants = []
        for scale in (1,2,3,4,5,8,10,20,50,100,1000,10000):
            weights = [0]*len(points)
            for i, coeff in zip(remaining,fit.x,strict=True):
                weights[i] = max(0,round(scale*coeff))
            cap = max(sum(weights[i] for i in row) for row in subsets)
            total = sum(weights)
            if total <= (target-2)*cap:
                continue
            pack = {"samples":[[*point, wt] for point,wt in zip(points,weights) if wt],
                    "max_plane_weight":cap,"total_weight":total}
            useful = {a for a in unseen if total > weight_of(pack,m,*a)+(target-2)*cap}
            variants.append((len(useful), -cap, -len(pack["samples"]), pack, useful))
        if not variants:
            return {"status":"inconclusive","anchor":[u,v],"lp_value": -fit.fun}
        _,_,_,pack,useful = max(variants,key=lambda t:(t[1] >= -120, t[0], t[1], t[2]))
        unseen -= useful
        packs.append(pack)
    # Trim redundancies discovered late in the sequence.
    for p in packs[:]:
        other=[q for q in packs if q is not p]
        if all(any(q["total_weight"] > weight_of(q,m,*a)+(target-2)*q["max_plane_weight"]
                   for q in other) for a in anchors):
            packs=other
    return {"status":"certified","bits":bits,"height":h,"width":w,"modulus":m,"lower":target,"packs":packs}


def check(r):
    from .modular_packing import check as check_modular
    m,t = r["modulus"],r["lower"]
    if r["status"]!="certified" or type(t) is not int or t<2:
        raise ValueError("Expected a conditional lower bound of at least two")
    ratios = []
    for pack in r["packs"]:
        cap, total = pack["max_plane_weight"],pack["total_weight"]
        if type(cap) is not int or cap<=0:
            raise ValueError("Invalid packing cap")
        reconstructed = {**r,**pack,"certified_lower":(total+cap-1)//cap}
        ratios.append(str(check_modular(reconstructed)))
    for u in range(m):
        for v in range(m):
            if not any(pack["total_weight"]>weight_of(pack,m,u,v)+(t-2)*pack["max_plane_weight"]
                       for pack in r["packs"]):
                raise ValueError(f"Uncovered origin plane with slopes {u},{v}")
    return {"verified_anchor_planes":m*m,"packing_ratios":ratios}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bits",type=int,default=2)
    p.add_argument("--height",type=int,required=True)
    p.add_argument("--width",type=int,required=True)
    p.add_argument("--modulus",type=int,required=True)
    p.add_argument("--lower",type=int,required=True)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    r=discover(a.bits,a.height,a.width,a.modulus,a.lower)
    if r["status"]=="certified": print(check(r))
    else: print(r)
    if a.output:a.output.write_text(json.dumps(r,indent=2)+"\n")
