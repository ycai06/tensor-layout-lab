"""Separate symbolic-stride addresses by the first root axis on which they differ."""
from collections import Counter
from itertools import permutations, islice, product
import islpy as isl

from .oracle import expr
from .poly_identity import D, at_coordinates, hull_equations, point_values, text_set
from .poly_positive import arithmetic_sample, positive_certificate
from .polynomial import Poly, PolynomialLimit, address, reduce_equalities


def separating_modulus(poly):
    p = poly.integer_ratio()
    active = sorted(set(i for m in p for i in m))
    reduced = [(c,tuple(active.index(i) for i in m)) for m,c in p.items()]
    for modulus in (2,3,4,5,8):
        if modulus**len(active) > 4096: continue
        for values in product(range(modulus),repeat=len(active)):
            total = 0
            for c,monomial in reduced:
                term = c
                for i in monomial: term *= values[i]
                total += term
            if total%modulus==0: break
        else: return modulus
    return None


def check_piece(part, delta):
    p = part.lift().flatten()
    n = p.dim(D)
    names = [f"v{i}" for i in range(n)]
    residual = reduce_equalities(delta,hull_equations(p))
    factors = residual.affine_zero_factors()
    if factors is not None:
        for factor in factors:
            bad = p.to_set().intersect(text_set(p.get_ctx(),n,[factor.linear_text(names)+" = 0"]))
            if not bad.is_empty(): return "alias",point_values(bad.sample_point())[:part.dim(D)]
        return "affine factors",None
    initial = point_values(p.sample_point())
    value = delta.evaluate(initial)
    if value==0: return "alias",initial[:part.dim(D)]
    modulus = separating_modulus(residual)
    if modulus: return f"residues mod {modulus}",None
    # A strictly positive or strictly negative integer gap suffices.
    sign = 1 if value>0 else -1
    if positive_certificate(p,delta.scale(sign)-Poly.constant(1)) is not None:
        return ("positive gap" if sign==1 else "negative gap"),None
    sample = arithmetic_sample(p,delta,zero=True)
    if sample is not None: return "alias",sample[:part.dim(D)]
    return "unknown",None


def candidate_orders(spec,params):
    rank = len(spec["shape"])
    natural = tuple(range(rank))
    by_stride = tuple(sorted(natural,key=lambda i:-abs(expr(spec["strides"][i],params))))
    seen = set()
    for order in (natural,by_stride,natural[::-1],*islice(permutations(natural),12)):
        if order not in seen:
            seen.add(order)
            yield order


def first_difference(rel, roots, order, chosen):
    rank = len(order)
    x,y = ([f"{name}{i}" for i in range(rank)] for name in ("x","y"))
    k = order.index(chosen)
    conditions = [f"{x[i]} = {y[i]}" for i in order[:k]]
    conditions.append(f"{x[chosen]} < {y[chosen]}")
    oriented = rel.mapping(x,y,conditions).intersect_domain(roots).intersect_range(roots)
    return oriented.wrap().flatten().move_dims(D,0,isl.dim_type.param,0,len(rel.names))


def output_witness(rel,v,root_pair,rank):
    n=len(rel.names)
    params=root_pair[:n]
    domain=rel.set([],[f"par_{name} = {x}" for name,x in zip(rel.names,params,strict=True)]).params()
    forward=v.forward.intersect_params(domain)
    def outputs(start):
        src = at_coordinates(forward.domain(),range(rank),root_pair[start:start+rank])
        return forward.intersect_domain(src).range()
    left,right = outputs(n),outputs(n+rank)
    both = isl.Map.from_domain_and_range(left,right).wrap().flatten()
    if both.is_empty(): raise ArithmeticError("root witness has no live outputs")
    return both


def check_alias(rel,spec,v):
    # A live root with two outputs immediately gives an alias, independently
    # of all stride expressions.
    if not v.forward.is_single_valued():
        same_root = v.forward.reverse().apply_range(v.forward)
        pairs = same_root.intersect(isl.Map.lex_lt(v.box.space))
        return pairs.wrap().flatten(), {"reason":"replicated live root"}
    roots = v.forward.domain()
    rank,n = len(spec["shape"]),len(rel.names)
    params = {name:Poly.variable(i) for i,name in enumerate(rel.names)}
    a,b = [address(spec,params,[Poly.variable(n+i+side*rank) for i in range(rank)]) for side in (0,1)]
    point,_ = rel.sample(rel.params)
    for order in candidate_orders(spec,point):
        counts = Counter()
        unresolved = False
        for chosen in order:
            domain = first_difference(rel,roots,order,chosen)
            for part in domain.get_basic_sets():
                if part.is_empty(): continue
                method,values = check_piece(part,b-a)
                if values is not None:
                    return output_witness(rel,v,values,rank),{"reason":"two root addresses coincide"}
                counts[method] += 1
                unresolved |= method=="unknown"
        if not unresolved:
            return None,{"reason":"distinct root addresses","axis_order":list(order),"pieces":dict(counts)}
    raise PolynomialLimit("no complete separation of distinct live roots")
