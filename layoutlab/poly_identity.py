"""Decide a polynomial identity on a union of integer polyhedra, within limits.

For one lifted basic set P, its recession cone C preserves feasibility under
addition. Each nonempty coset of span(C) meeting P contains x + N*v1 + ... +
N*vk for independent integral directions spanning C. A polynomial vanishes on
this grid precisely when it vanishes on the entire coset. The quotient of P by
span(C) is bounded. Budget the number of visited cosets explicitly.
"""
import islpy as isl
from .polynomial import Poly, PolynomialLimit


D = isl.dim_type.set


def point_values(point):
    return [point.get_coordinate_val(D,i).to_python() for i in range(point.get_space().dim(D))]


def linear_constraint(c, rank, homogeneous=False):
    p = Poly.constant(0 if homogeneous else c.get_constant_val().to_python())
    for j in range(rank):
        value = c.get_coefficient_val(D,j).to_python()
        if value: p[(j,)] = value
    return p


def hull_equations(domain):
    # A rational affine equality over visible coordinates is valid on the domain.
    hull = domain.affine_hull().remove_divs()
    return [linear_constraint(c,hull.dim(D)) for c in hull.get_constraints() if c.is_equality()]


def text_set(ctx, rank, clauses):
    names = ",".join(f"v{i}" for i in range(rank))
    formula = " and ".join(f"({c})" for c in clauses) or "1=1"
    return isl.Set.read_from_str(ctx,f"{{ [{names}] : {formula} }}")


def recession_basis(part):
    rank = part.dim(D)
    names = [f"v{i}" for i in range(rank)]
    if part.dim(isl.dim_type.div): raise ValueError("lift local divisions before homogenization")
    inequalities = []
    for constraint in part.get_constraints():
        linear = linear_constraint(constraint,rank,True).linear_text(names)
        inequalities.append(linear + (" = 0" if constraint.is_equality() else " >= 0"))
    directions = text_set(part.get_ctx(),rank,inequalities)
    zero = text_set(part.get_ctx(),rank,[f"{x}=0" for x in names])
    span = zero
    basis = []
    while not directions.is_subset(span):
        pt = directions.subtract(span).sample_point()
        basis.append(point_values(pt))
        span = span.union(isl.Set.from_point(pt)).affine_hull().to_set()
    return basis, hull_equations(span)


def on_grid(poly, origin, directions):
    coordinates = []
    for axis,base in enumerate(origin):
        term = Poly.constant(base)
        for j,d in enumerate(directions):
            if d[axis]: term[(j,)] = d[axis]
        coordinates.append(term)
    result = Poly()
    for monomial,coef in poly.items():
        term = Poly.constant(coef)
        for variable in monomial: term = term * coordinates[variable]
        result = result + term
    return result


def nonzero_grid_point(poly, origin, directions):
    """Successively specialize each variable using its degree + 1 trial values."""
    grid = on_grid(poly,origin,directions)
    if not grid: return None
    point = list(origin)
    for j,d in enumerate(directions):
        degree = max(m.count(j) for m in grid)
        # A nonzero polynomial over Q in t has at most degree many roots,
        # including when its coefficients lie in Q[remaining variables].
        for t in range(degree+1):
            restricted = grid.substitute(j,Poly.constant(t))
            if restricted:
                grid = restricted
                point = [x+t*dx for x,dx in zip(point,d,strict=True)]
                break
        else: raise ArithmeticError("grid interpolation failed")
    if not poly.evaluate(point): raise ArithmeticError("grid witness is a root")
    return point


def at_coordinates(domain, axes, values):
    for axis,value in zip(axes,values,strict=True):
        domain = domain.fix_val(D,axis,isl.Val.read_from_str(domain.get_ctx(),str(value)))
    return domain


def coset_search(part, poly, budget):
    lifted = part.lift().flatten()
    rank = lifted.dim(D)
    basis,equations = recession_basis(lifted)
    names = [f"v{i}" for i in range(rank)]
    remaining = lifted.to_set()
    while not remaining.is_empty():
        if not budget[0]: raise PolynomialLimit("integer-fiber limit reached")
        budget[0] -= 1
        origin = point_values(remaining.sample_point())
        point = nonzero_grid_point(poly,origin,basis)
        if point is not None:
            return point[:part.dim(D)]
        # Removing from 'remaining' affects which cosets are visited. All
        # generated witness directions need only stay feasible in 'lifted'.
        equations_here = [(p-Poly.constant(p.evaluate(origin))).linear_text(names)+" = 0"
                          for p in equations]
        fiber = text_set(part.get_ctx(),rank,equations_here)
        remaining = remaining.subtract(fiber)
    return None


def violation_set(domain, poly, *, max_fibers=256):
    """Return one nonempty set of bad inputs, or None if all inputs satisfy p=0."""
    from .polynomial import reduce_equalities
    if domain.dim(isl.dim_type.param): raise ValueError("move parameters into coordinates first")
    ctx = domain.get_ctx()
    rank = domain.dim(D)
    names = [f"v{i}" for i in range(rank)]
    budget = [max_fibers]
    for part in domain.get_basic_sets():
        s = part.to_set()
        if s.is_empty(): continue
        residual = reduce_equalities(poly,hull_equations(s))
        if not residual: continue
        nonzero = residual.nonzero_conditions(names)
        if nonzero is not None:
            bad = s.intersect(text_set(ctx,rank,nonzero))
            if not bad.is_empty(): return bad
            continue
        # Existentially project all coordinates absent from the residual.
        # Pull a found witness back to the original set, preserving indices.
        active = sorted(set(i for m in residual for i in m))
        reduced = Poly({tuple(active.index(i) for i in m):c for m,c in residual.items()})
        projected = s
        for axis in reversed(range(rank)):
            if axis not in active: projected = projected.project_out(D,axis,1)
        for piece in projected.get_basic_sets():
            values = coset_search(piece,reduced,budget)
            if values is not None:
                bad = at_coordinates(s,active,values)
                if bad.is_empty(): raise ArithmeticError("projected witness has no preimage")
                return bad
    return None
