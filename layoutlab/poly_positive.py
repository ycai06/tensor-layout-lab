"""Find checkable nonnegativity identities on lifted integer polyhedra.

For a fixed degree budget, seek p = sum w_i * product_j g_ij modulo
the known affine equalities, with rational w_i >= 0 and g_ij >= 0.
The search is sufficient. Failure to find weights leaves the claim open.
"""
from itertools import combinations_with_replacement
from fractions import Fraction
from math import comb, lcm
import islpy as isl

from .poly_identity import D, at_coordinates, hull_equations, linear_constraint, point_values, text_set
from .polynomial import Poly, PolynomialLimit, reduce_equalities


def weights(target, candidates):
    """Find rational weights by phase-I simplex and check the coefficient identity."""
    from .conic import coefficients
    result = coefficients(target,candidates)
    if result is None: return None
    recomposed = Poly()
    for w,p in zip(result,candidates,strict=True):
        if w: recomposed += p.scale(w)
    if min(result)<0 or recomposed != target:
        raise ArithmeticError("invalid rational coefficient certificate")
    return result


def positive_certificate(part, target):
    if part.dim(isl.dim_type.div): raise ValueError("lift local coordinates first")
    rank = part.dim(D)
    eqs = hull_equations(part)
    reduced = reduce_equalities(target,eqs)
    if not reduced: return []
    factors,raw = [],[]
    used = set()
    for c in part.get_constraints():
        if c.is_equality(): continue
        original = linear_constraint(c,rank)
        factor = reduce_equalities(original,eqs)
        key = tuple(sorted(factor.items()))
        if key in used or not any(m for m in factor): continue
        used.add(key)
        factors.append(factor)
        raw.append(original)
    degree = max(map(len,reduced))
    if degree > 5 or comb(len(factors)+degree,degree)>512:
        return None
    terms,indices = [],[]
    seen = set()
    for length in range(degree+1):
        for group in combinations_with_replacement(range(len(factors)),length):
            value = Poly.constant(1)
            for i in group: value *= factors[i]
            key = tuple(sorted(value.items()))
            if key in seen: continue
            seen.add(key)
            terms.append(value)
            indices.append(group)
    w = weights(reduced,terms)
    if w is None: return None
    return [(coefficient,[raw[i] for i in group])
            for coefficient,group in zip(w,indices,strict=True) if coefficient]


def leaf_certificate(part, target):
    weights = positive_certificate(part, target)
    if weights is not None:
        return weights
    reduced = reduce_equalities(target, hull_equations(part))
    if any(len(term)>1 for term in reduced):
        return None
    scale = lcm(*(c.denominator for c in reduced.values()))
    integral = reduced.scale(scale)
    rank = part.dim(D)
    names = [f"v{i}" for i in range(rank)]
    negative = text_set(part.get_ctx(), rank, [integral.linear_text(names)+" < 0"])
    if not part.to_set().intersect(negative).is_empty():
        return None
    # The exporter verifies this implied affine inequality from the actual
    # integer premises with lia, then checks the polynomial identity by ring.
    return [(Fraction(1, scale), [integral])]


def split_certificate(part, target, limit=16):
    """Split one integral slack into its zero face and its positive interior."""
    tried = 0
    for constraint in part.get_constraints():
        if constraint.is_equality():
            continue
        slack = constraint.get_aff()
        # A nonnegative integral slack is either zero or at least one.
        if not slack.get_denominator_val().is_one():
            continue
        face = part.add_constraint(isl.Constraint.equality_from_aff(slack))
        interior = part.add_constraint(isl.Constraint.inequality_from_aff(slack - 1))
        if face.is_empty() or interior.is_empty():
            continue
        tried += 1
        if all(leaf_certificate(branch, target) is not None for branch in (face, interior)):
            return linear_constraint(constraint, part.dim(D)), face, interior
        if tried >= limit:
            break
    return None


def arithmetic_sample(part, target, *, zero=False):
    """Z3 may propose a point. Check the sign and ISL membership directly."""
    import z3
    rank = part.dim(D)
    xs = [z3.Int(f"p{i}") for i in range(rank)]
    def translate(poly):
        total = z3.IntVal(0)
        for monomial,c in poly.items():
            if int(c) != c: raise ValueError("expected integral inequality")
            term = z3.IntVal(int(c))
            for i in monomial: term *= xs[i]
            total += term
        return total
    solver = z3.Solver()
    solver.set(timeout=350)
    for c in part.get_constraints():
        t = translate(linear_constraint(c,rank))
        solver.add(t==0 if c.is_equality() else t>=0)
    value = translate(target)
    solver.add(value==0 if zero else value<0)
    if solver.check()!=z3.sat: return None
    m = solver.model()
    values = [m.eval(x,model_completion=True).as_long() for x in xs]
    valid = at_coordinates(part,range(rank),values)
    observed = target.evaluate(values)
    if valid.is_empty() or (observed!=0 if zero else observed>=0):
        raise ArithmeticError("invalid proposed arithmetic point")
    return values


def check_nonnegative(domain, target):
    """Return bad original coordinates, None for proved, or raise on inconclusive."""
    rank = domain.dim(D)
    names = [f"v{i}" for i in range(rank)]
    unresolved = False
    for part in domain.get_basic_sets():
        if part.is_empty(): continue
        lifted = part.lift().flatten()
        residual = reduce_equalities(target,hull_equations(lifted))
        if any(len(m)>1 for m in residual):
            sample = point_values(lifted.sample_point())
            if target.evaluate(sample)>=0:
                if positive_certificate(lifted,target) is not None: continue
                sample = arithmetic_sample(lifted,target)
                if sample is None:
                    if split_certificate(lifted, target) is not None:
                        continue
                    unresolved = True
                    continue
        else:
            all_names = [*names,*(f"v{i}" for i in range(rank,lifted.dim(D)))]
            neg = lifted.to_set().intersect(text_set(domain.get_ctx(),lifted.dim(D),
                                          [residual.linear_text(all_names)+" < 0"]))
            if neg.is_empty(): continue
            sample = point_values(neg.sample_point())
        return at_coordinates(part.to_set(),range(rank),sample[:rank])
    if unresolved: raise PolynomialLimit("no nonnegativity certificate or negative witness")
    return None
