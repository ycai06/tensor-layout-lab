"""Exact sparse rational polynomials in numbered variables.

A monomial stores the sorted sequence of variable IDs, including
multiplicities. The empty monomial denotes a constant.
"""
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import gcd, lcm


class PolynomialLimit(ValueError):
    pass


class Poly(dict):
    @classmethod
    def constant(cls, n):
        return cls({():n}) if n else cls()

    @classmethod
    def variable(cls, index):
        return cls({(index,):1})

    def __add__(self, other):
        result = self.copy()
        for monomial, coeff in other.items():
            result[monomial] = result.get(monomial,0) + coeff
            if not result[monomial]: del result[monomial]
        return Poly(result)

    def scale(self, n):
        return Poly({m:c*n for m,c in self.items()}) if n else Poly()

    def __sub__(self, other):
        return self + other.scale(-1)

    def __mul__(self, other):
        if len(self)*len(other) > 32_768:
            raise PolynomialLimit("polynomial expansion exceeds product limit")
        result = Counter()
        for m,a in self.items():
            for n,b in other.items():
                result[tuple(sorted(m+n))] += a*b
        return Poly({m:c for m,c in result.items() if c})

    def substitute(self, variable, replacement):
        powers = {0:Poly.constant(1)}
        result = Poly()
        for m,c in self.items():
            multiplicity = m.count(variable)
            if multiplicity == 0:
                result = result + Poly({m:c})
                continue
            while multiplicity not in powers:
                degree = len(powers)
                powers[degree] = powers[degree-1] * replacement
            rest = tuple(i for i in m if i != variable)
            result = result + Poly({rest:c}) * powers[multiplicity]
        return result

    def evaluate(self, values):
        result = 0
        for monomial,c in self.items():
            term = c
            for i in monomial: term *= values[i]
            result += term
        return result

    def linear_text(self, variables):
        if any(len(m)>1 for m in self): raise ValueError("nonlinear expression")
        integers = self.integer_ratio()
        if not integers: return "0"
        terms = [str(c) if not m else f"({c} * {variables[m[0]]})" for m,c in sorted(integers.items())]
        return "(" + " + ".join(terms) + ")"

    def integer_ratio(self):
        """Normalize by a strictly positive rational, preserving sign and zeros."""
        den = lcm(*(Fraction(c).denominator for c in self.values()))
        integers = {m:int(c*den) for m,c in self.items()}
        common = reduce(gcd,(abs(c) for c in integers.values()),0) or 1
        return Poly({m:c//common for m,c in integers.items()})

    def affine_zero_factors(self):
        """The polynomial is zero exactly on the union of these hyperplanes."""
        if not self: return [Poly()]
        common = reduce(lambda a,b:a & b,(Counter(m) for m in self))
        reduced = Poly({tuple(sorted((Counter(m)-common).elements())):c for m,c in self.items()})
        if any(len(m)>1 for m in reduced): return None
        return [Poly.variable(i) for i in sorted(common)] + [reduced]

    def nonzero_conditions(self, variables):
        factors = self.affine_zero_factors()
        if factors is None: return None
        return [factor.linear_text(variables)+" != 0" for factor in factors]


def expression(node, params):
    if type(node) is int: return Poly.constant(node)
    if isinstance(node,str): return params[node]
    op,a,b = node
    a,b = expression(a,params),expression(b,params)
    if op == "+": return a+b
    if op == "-": return a-b
    if op == "*": return a*b
    raise ValueError("unsupported polynomial operator")


def address(spec, params, axes):
    if "strides" in spec:
        strides = [expression(s,params) for s in spec["strides"]]
    else:
        suffix = Poly.constant(1)
        strides = []
        for dim in reversed(spec["shape"][1:]):
            strides.append(suffix)
            suffix = suffix * expression(dim,params)
        strides.append(suffix)
        strides.reverse()
    value = expression(spec.get("offset",0),params)
    for x,s in zip(axes,strides,strict=True): value = value + x*s
    return value


def reduce_equalities(polynomial, equalities):
    """Eliminate a pivot from both the target and all later equalities."""
    eqs = list(equalities)
    while eqs:
        eq = Poly(eqs.pop())
        variables = [m[0] for m in eq if m]
        if not variables:
            if eq: raise ValueError("inconsistent hull equalities")
            continue
        pivot = max(variables)
        coefficient = eq.pop((pivot,))
        replacement = eq.scale(Fraction(-1,coefficient))
        polynomial = polynomial.substitute(pivot,replacement)
        eqs = [e.substitute(pivot,replacement) for e in eqs]
    return polynomial


def equality_multipliers(target, equations):
    """Return remainder and multipliers q with target = remainder + sum(q_i * e_i)."""
    basis = {}
    for j,eq in enumerate(equations):
        current = Poly(eq)
        combination = Poly.variable(j)   # linear combination of original rows
        while current:
            pivots = [m[0] for m in current if m]
            if not pivots: raise ValueError("inconsistent affine equalities")
            pivot = max(pivots)
            lead = current[(pivot,)]
            if pivot not in basis:
                inv = Fraction(1,lead)
                basis[pivot] = (current.scale(inv),combination.scale(inv))
                break
            row,coefficients = basis[pivot]
            current -= row.scale(lead)
            combination -= coefficients.scale(lead)
    rem = Poly(target)
    multipliers = [Poly() for _ in equations]
    for pivot,(row,coefficients) in sorted(basis.items(),reverse=True):
        while True:
            quotient = Poly()
            for m,c in rem.items():
                if pivot in m:
                    i = m.index(pivot)
                    quotient[m[:i]+m[i+1:]] = c
            if not quotient: break
            rem -= quotient * row
            for (j,),factor in coefficients.items():
                multipliers[j] += quotient.scale(factor)
    return rem,multipliers
