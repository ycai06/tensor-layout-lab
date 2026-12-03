"""Export Coq obligations for equality of two address polynomials on paired live roots."""
import argparse
import json
from math import lcm
from pathlib import Path

import islpy as isl
from .certificate import kernel_artifact
from .polyhedral import Relations, paired_addresses, verify_polyhedral, view
from .poly_identity import (D, hull_equations, linear_constraint, nonzero_grid_point,
                            point_values, recession_basis, text_set)
from .polynomial import Poly, PolynomialLimit, reduce_equalities


def flat_cover(part, difference, limit=256):
    """Find affine flats. The emitted Coq proof must establish their coverage."""
    hull = hull_equations(part)
    residual = reduce_equalities(difference,hull)
    if not residual: return [hull]
    factors = residual.affine_zero_factors()
    if factors is not None: return [[*hull, factor] for factor in factors]
    rank = part.dim(D)
    basis,normals = recession_basis(part)
    remaining = part.to_set()
    flats = []
    names = [f"v{i}" for i in range(rank)]
    while not remaining.is_empty():
        if len(flats) >= limit: raise PolynomialLimit("certificate flat limit reached")
        origin = point_values(remaining.sample_point())
        if nonzero_grid_point(residual,origin,basis) is not None:
            raise ValueError("a live root violates the polynomial identity")
        flat = [p-Poly.constant(p.evaluate(origin)) for p in normals]
        flats.append(flat)
        remaining = remaining.subtract(text_set(part.get_ctx(),rank,
                                       [p.linear_text(names)+" = 0" for p in flat]))
    return flats


def coq_expression(poly, names):
    terms = []
    for m,c in sorted(poly.items()):
        if int(c) != c: raise ValueError("Coq expression needs integer coefficients")
        factors = [f"({int(c)})",*(names[i] for i in m)]
        terms.append("("+" * ".join(factors)+")")
    return "("+" + ".join(terms)+")" if terms else "0"


def term(x):
    if type(x) is int: return f"({x})"
    if isinstance(x,str): return "p_"+x
    op,a,b = x
    if op not in ("+","-","*"): raise ValueError("unknown arithmetic operator")
    return f"({term(a)} {op} {term(b)})"


def source_address(spec, coords):
    """Transcribe raw JSON to Coq, keeping products unexpanded and dense indexing in Horner form."""
    if "strides" in spec:
        terms = [f"({i} * {term(s)})" for i,s in zip(coords,spec["strides"],strict=True)]
        linear = "("+" + ".join(terms)+")"
    else:
        linear = coords[0]
        for i,extent in zip(coords[1:],spec["shape"][1:],strict=True):
            linear = f"(({linear} * {term(extent)}) + {i})"
    return f"({term(spec.get('offset',0))} + {linear})"


def theorem(index, part, addresses, labels, raw):
    n = part.dim(D)
    names = labels + [f"local{i}" for i in range(n-len(labels))]
    a,b = addresses
    flats = flat_cover(part,a-b)
    assumptions = []
    for c in part.get_constraints():
        expr = coq_expression(linear_constraint(c,n),names)
        assumptions.append(expr + (" = 0" if c.is_equality() else " >= 0"))
    body = " ->\n    ".join([*assumptions,raw[0]+" = "+raw[1]])
    cases = []
    for flat in flats:
        equalities = [coq_expression(p.integer_ratio(),names)+" = 0" for p in flat]
        cases.append("("+" /\\ ".join(equalities)+")" if equalities else "True")
    # Cover is integer linear arithmetic. The identity on each disjunct is a
    # polynomial implication of its equalities. Coq checks both independently.
    tactic = ("repeat match goal with H : _ \\/ _ |- _ => destruct H end;\n  "
              "repeat match goal with H : _ /\\ _ |- _ => destruct H end;\n  "
              "first [solve [ring] | nsatz].")
    name = f"paired_live_addresses_{index}"
    return f"""Theorem {name} : forall {' '.join(names)} : Z,
    {body}.
Proof.
  intros.
  assert (Hcover : {' \\/ '.join(cases) or 'False'}) by lia.
  {tactic}
Qed.
Print Assumptions {name}.
"""


def equality_proof(target, weights, denominator, part, names, left, right):
    """Emit a ring identity with explicit ideal multipliers for the affine equalities."""
    from .polynomial import equality_multipliers
    delta = target.scale(denominator)
    for w,factors in weights:
        product = Poly.constant(int(denominator*w))
        for f in factors: product *= f
        delta -= product
    eqs = hull_equations(part)
    rem,qs = equality_multipliers(delta,eqs)
    if rem: raise ValueError("nonzero certificate remainder")
    terms = [(q,e) for q,e in zip(qs,eqs,strict=True) if q]
    if not terms: return [f"  assert (Hidentity : {left} = {right}) by ring."]
    k = lcm(*(coef.denominator for q,_ in terms for coef in q.values()))
    products = [f"({coq_expression(q.scale(k),names)} * {coq_expression(e,names)})" for q,e in terms]
    total = "("+" + ".join(products)+")"
    steps = [f"  assert (Hidentity : {left} = {right}).","  {",
             f"    assert (Hring : {k} * ({left} - {right}) = {total}) by ring."]
    for i,(_,e) in enumerate(terms):
        steps.append(f"    assert (E{i} : {coq_expression(e,names)} = 0) by lia.")
    steps += [f"    assert (Hz : {total} = 0) by (rewrite "+", ".join(f"E{i}" for i in range(len(terms)))+"; ring).",
              "    rewrite Hz in Hring. apply Z.mul_eq_0 in Hring.",
              "    destruct Hring as [Hbad | Hzero]; [discriminate | now apply Z.sub_move_0_r].","  }"]
    return steps


def positive_theorem(name, part, target, labels, raw):
    from .poly_positive import leaf_certificate
    n = part.dim(D)
    names = [*labels,*(f"local{i}" for i in range(n-len(labels)))]
    weights = leaf_certificate(part,target)
    if weights is None:
        from .poly_positive import split_certificate
        split = split_certificate(part, target)
        if split is None:
            raise ValueError("no product certificate or certified face split for this obligation")
        slack, face, interior = split
        bind = "forall "+" ".join(names)+" : Z, " if names else ""
        constraints = [coq_expression(linear_constraint(c,n),names)+(" = 0" if c.is_equality() else " >= 0")
                       for c in part.get_constraints()]
        proposition = " ->\n    ".join([*constraints, raw+" >= 0"])
        branches = [positive_theorem(name+suffix, region, target, labels, raw)
                    for suffix, region in [("_zero",face),("_positive",interior)]]
        branch_args = " ".join(names)
        branches.append(f"Theorem {name} : {bind}{proposition}.\nProof. intros.\n"
                        f"  destruct (Z.eq_dec ({coq_expression(slack,names)}) 0).\n"
                        f"  - apply ({name}_zero {branch_args}); lia.\n"
                        f"  - apply ({name}_positive {branch_args}); lia.\nQed.\nPrint Assumptions {name}.")
        return "\n\n".join(branches)
    denominator = lcm(*(w.denominator for w,_ in weights))
    products = []
    for w,factors in weights:
        weight = str(int(w*denominator))
        products.append("("+" * ".join([weight,*(coq_expression(p,names) for p in factors)])+")")
    total = "("+" + ".join(products)+")" if products else "0"
    assumptions = []
    for c in part.get_constraints():
        factor = coq_expression(linear_constraint(c,n),names)
        assumptions.append(factor+(" = 0" if c.is_equality() else " >= 0"))
    body = " ->\n    ".join([*assumptions,f"{raw} >= 0"])
    proofs = [f"  assert (Hp{i} : 0 <= {product}) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg])."
              for i,product in enumerate(products)]
    binder = "forall "+" ".join(names)+" : Z, " if names else ""
    return "\n".join([f"Theorem {name} : {binder}\n    {body}.","Proof.","  intros.",
                     *equality_proof(target,weights,denominator,part,names,f"{denominator} * {raw}",total),
                     *proofs,f"  assert (Hsum : 0 <= {denominator} * {raw}) by (rewrite Hidentity; lia).",
                     "  lia.","Qed.",f"Print Assumptions {name}."])


def bounds_case(spec, directory, replaying):
    from .polyhedral import bounds_obligations
    rel = Relations(spec,2_000_000)
    v = view(rel,spec["layout"])
    params = ["p_"+p for p in rel.names]
    coords = [f"root{i}" for i in range(len(spec["layout"]["shape"]))]
    labels = [*params,*(f"out{i}" for i in range(len(v.shape))),*coords]
    addr = source_address(spec["layout"],coords)
    cap = term(spec["capacity"])
    raw = {"capacity":cap,"lower_bound":addr,"upper_bound":f"(({cap} - 1) - {addr})"}
    lines = ["From Coq Require Import ZArith Lia Nsatz.","Open Scope Z_scope."]
    record = {"scope":"capacity validity and polynomial bounds on translated live roots","domains":{}}
    for kind,domain,target in bounds_obligations(rel,spec,v):
        record["domains"][kind] = str(domain)
        for i,part in enumerate(domain.get_basic_sets()):
            if not part.is_empty():
                lines.append(positive_theorem(f"{kind}_{i}",part.lift().flatten(),target,
                                              params if kind=="capacity" else labels,raw[kind]))
    kernel_artifact(spec,"\n\n".join(lines)+"\n",directory,replaying,{"domain.json":record})
    return record


def check_case(spec,directory,replaying=False):
    if spec["check"] not in ("equivalent","in_bounds"): raise ValueError("expected equivalence or bounds")
    status = verify_polyhedral(spec)
    if status["status"] != "proved": raise ValueError(f"forward checker returned {status}")
    if spec["check"] == "in_bounds": return bounds_case(spec,directory,replaying)
    rel = Relations(spec,2_000_000)
    specs = [spec["left"],spec["right"]]
    views = [view(rel,s) for s in specs]
    joint,addresses = paired_addresses(rel,specs,views)
    labels = (["p_"+p for p in rel.names] + [f"out{i}" for i in range(len(views[0].shape))] +
              [f"left{i}" for i in range(len(specs[0]["shape"]))] +
              [f"right{i}" for i in range(len(specs[1]["shape"]))])
    pieces = [part.lift().flatten() for part in joint.get_basic_sets() if not part.is_empty()]
    lines = ["From Coq Require Import ZArith Lia Nsatz.","Open Scope Z_scope."]
    if pieces:
        raw = [source_address(spec,[f"{prefix}{j}" for j in range(len(spec["shape"]))])
               for spec,prefix in zip(specs,("left","right"),strict=True)]
        lines.extend(theorem(i,p,addresses,labels,raw) for i,p in enumerate(pieces))
    else:
        # Without any paired live reads there is no address identity obligation.
        lines.append("Example empty_relation_address_obligation : True. Proof. exact I. Qed.")
    record = dict(ordered_coordinates=labels,paired_domain=str(joint),obligations=len(pieces),
                  scope="address equality on translated common live roots")
    kernel_artifact(spec,"\n\n".join(lines)+"\n",directory,replaying,{"domain.json":record})
    return record


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    args = p.parse_args()
    print(json.dumps(check_case(json.loads(args.spec.read_text()),args.directory,args.replay),indent=2))
