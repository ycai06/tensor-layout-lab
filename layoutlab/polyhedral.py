"""Forward integer relations for guarded tensor views, using optional islpy.

The shared JSON parser is used for syntax checks only. All set construction,
stage side conditions, composition and emptiness decisions below use ISL.
"""
from dataclasses import dataclass
import argparse
import json
from pathlib import Path

import islpy as isl

from .layout import compile_layout, fields, SpecError
from .verify import Investigation
from .polynomial import PolynomialLimit


class OutsideFragment(ValueError):
    """This integer relation is outside the supported translation."""


def arith(op, left, right):
    if type(left) is int and type(right) is int:
        if op == "+": return left + right
        if op == "-": return left - right
        if op == "*": return left * right
        if op == "div": return left // right
        if op == "mod": return left % right
    if op == "*":
        if type(left) is not int:
            if type(right) is not int:
                raise OutsideFragment("product of two nonconstant terms")
            left, right = right, left
        if left == 0: return 0
        if left == 1: return right
    if op == "div": return f"floor(({left})/{right})"
    if op == "mod": return f"(({left}) mod {right})"
    return f"({left} {op} {right})"


def term(expr, axes=()):
    if type(expr) is int: return expr
    if isinstance(expr, str): return "par_" + expr
    if expr[0] == "idx": return axes[expr[1]]
    return arith(expr[0], term(expr[1], axes), term(expr[2], axes))


def pred(expr, axes):
    if type(expr) is bool: return "1=1" if expr else "1=0"
    op = expr[0]
    if op == "not": return f"not ({pred(expr[1], axes)})"
    if op in ("and", "or"):
        return f"({pred(expr[1], axes)}) {op} ({pred(expr[2], axes)})"
    return f"{term(expr[1], axes)} {op} {term(expr[2], axes)}"


def variables(prefix, rank):
    return [f"{prefix}{i}" for i in range(rank)]


def vector(items):
    return "[" + ",".join(map(str, items)) + "]"


def conjunction(clauses):
    return " and ".join(f"({c})" for c in clauses) or "1=1"


class InvalidInstance(Exception):
    def __init__(self, reason, sample):
        self.reason, self.sample = reason, sample


class Relations:
    def __init__(self, spec, max_operations):
        self.ctx = isl.Context()
        self.ctx.set_max_operations(max_operations)
        bounds = spec.get("parameters", {})
        self.names = list(bounds)
        self.prefix = vector([term(name) for name in self.names]) + " -> "
        clauses = []
        for name, (minimum, maximum) in bounds.items():
            clauses.append(f"{minimum} <= {term(name)}")
            if maximum is not None: clauses.append(f"{term(name)} <= {maximum}")
        clauses.extend(pred(clause, []) for clause in spec.get("where", []))
        self.params = self.set([], clauses).params()
        if self.params.is_empty():
            raise InvalidInstance("parameter constraints admit no instance", None)

    def set(self, axes, clauses):
        return isl.Set.read_from_str(self.ctx, self.prefix + "{ " + vector(axes)
                                     + " : " + conjunction(clauses) + " }")

    def mapping(self, source, dest, clauses):
        return isl.Map.read_from_str(self.ctx, self.prefix + "{ " + vector(source)
                                     + " -> " + vector(dest) + " : " + conjunction(clauses) + " }")

    def box(self, shape):
        axes = variables("c", len(shape))
        return self.set(axes, [f"0 <= {x} < {n}" for x,n in zip(axes,shape,strict=True)]).intersect_params(self.params)

    def require(self, clauses, reason):
        bad = self.params.subtract(self.set([], clauses).params())
        if not bad.is_empty():
            raise InvalidInstance(reason, self.sample(bad)[0])

    def sample(self, points):
        # Read parameter coordinates from the very same point as the indices.
        pt = points.sample_point()
        def coord(kind, i): return pt.get_coordinate_val(kind,i).to_python()
        return ({name:coord(isl.dim_type.param,i) for i,name in enumerate(self.names)},
                [coord(isl.dim_type.set,i) for i in range(points.dim(isl.dim_type.set))])


@dataclass
class View:
    shape: list
    box: isl.Set
    forward: isl.Map  # root coordinate -> all live final coordinates


def view(rel, spec):
    shape = [term(n) for n in spec["shape"]]
    rel.require([f"{n} > 0" for n in shape], "root extents must be positive")
    box = rel.box(shape)
    route = box.identity()
    for index, op in enumerate(spec.get("ops", [])):
        kind = op["op"]
        src = variables("x", len(shape))
        expressions = src.copy()
        clauses = []
        side = []
        if kind == "permute":
            expressions = [src[j] for j in op["order"]]
            shape = [shape[j] for j in op["order"]]
        elif kind == "mask":
            clauses.append(pred(op["predicate"], src))
        else:
            a = op["axis"]
            extent, x = shape[a], src[a]
            if kind == "tile":
                t = op["size"]
                shape[a:a+1] = [arith("div",arith("+",extent,t-1),t), t]
                expressions[a:a+1] = [arith("div",x,t), arith("mod",x,t)]
            elif kind == "merge":
                width = shape[a+1]
                shape[a:a+2] = [arith("*",extent,width)]
                expressions[a:a+2] = [arith("+",arith("*",width,x),src[a+1])]
            elif kind == "pad":
                l, r = term(op["left"]), term(op["right"])
                side = [f"{l} >= 0", f"{r} >= 0"]
                expressions[a] = arith("+",x,l)
                shape[a] = arith("+",extent,arith("+",l,r))
            elif kind == "slice":
                start, step, count = (term(op[key]) for key in ("start","step","count"))
                last = arith("+",start,arith("*",step,arith("-",count,1)))
                side = [f"{step} != 0",f"{count} > 0",f"0 <= {start} < {extent}", f"0 <= {last} < {extent}"]
                clauses.append(f"{x} = {arith('+',start,arith('*',step,f'y{a}'))}")
                shape[a], expressions[a] = count, None
            elif kind == "broadcast":
                size = term(op["size"])
                side = [f"{extent} = 1",f"{size} > 0"]
                shape[a], expressions[a] = size, None
            elif kind == "swizzle":
                source, bits = src[op["source"]], op["bits"]
                block = 1 << bits
                side = [f"({extent}) mod {block} = 0"]
                # Equal upper fields. Each lower output bit is the parity
                # of the two corresponding input bits, independently.
                y = f"y{a}"
                clauses.append(f"{arith('div',x,block)} = {arith('div',y,block)}")
                for j in range(bits):
                    scale = 1 << j
                    total = arith("+",arith("div",x,scale),arith("div",source,scale))
                    clauses.append(f"{arith('mod',arith('div',y,scale),2)} = {arith('mod',total,2)}")
                expressions[a] = None
        if side: rel.require(side, f"stage {index} {kind} precondition")
        dest = variables("y", len(shape))
        clauses.extend(f"{y} = {e}" for y,e in zip(dest,expressions,strict=True) if e is not None)
        box = rel.box(shape)
        stage = rel.mapping(src,dest,clauses).intersect_range(box)
        route = route.apply_range(stage)
    return View(shape, box, route)


def address_map(rel, spec, v):
    axes = variables("x", len(spec["shape"]))
    if "strides" in spec:
        strides = [term(s) for s in spec["strides"]]
    else:
        stride = 1
        strides = []
        for extent in reversed(spec["shape"][1:]):
            strides.append(stride)
            stride = arith("*",stride,term(extent))
        strides.append(stride)
        strides.reverse()
    address = term(spec.get("offset",0))
    for x,s in zip(axes,strides,strict=True):
        address = arith("+",address,arith("*",s,x))
    return v.forward.reverse().apply_range(rel.mapping(axes,["addr"],[f"addr = {address}"]))


def paired_addresses(rel, specs, views):
    from .polynomial import Poly, address
    left,right = views
    # Each point contains the shared output followed by both roots. Keeping
    # the output distinguishes copies, including all independent broadcasts.
    joint = left.forward.reverse().range_product(right.forward.reverse()).wrap().flatten()
    n = len(rel.names)
    flat = joint.move_dims(isl.dim_type.set,0,isl.dim_type.param,0,n)
    params = {name:Poly.variable(i) for i,name in enumerate(rel.names)}
    cursor = n + len(left.shape)
    addresses = []
    for spec in specs:
        axes = [Poly.variable(cursor+i) for i in range(len(spec["shape"]))]
        addresses.append(address(spec,params,axes))
        cursor += len(axes)
    return flat,addresses


def polynomial_address_mismatch(rel, specs, views):
    from .poly_identity import violation_set
    flat,(left,right) = paired_addresses(rel,specs,views)
    bad = violation_set(flat,left-right)
    if bad is None: return None
    n = len(rel.names)
    return bad.move_dims(isl.dim_type.param,0,isl.dim_type.set,0,n)


def bounds_obligations(rel, spec, v):
    from .polynomial import Poly, address, expression
    n = len(rel.names)
    def flat(s):
        return s.move_dims(isl.dim_type.set,0,isl.dim_type.param,0,n)
    params = {name:Poly.variable(i) for i,name in enumerate(rel.names)}
    cap = expression(spec["capacity"],params)
    root = spec["layout"]
    axes = [Poly.variable(n+len(v.shape)+i) for i in range(len(root["shape"]))]
    ptr = address(root,params,axes)
    live = flat(v.forward.reverse().wrap().flatten())
    return [("capacity",flat(rel.params.from_params()),cap),
            ("lower_bound",live,ptr),("upper_bound",live,cap-Poly.constant(1)-ptr)]


def polynomial_bounds(rel, spec, v):
    from .poly_positive import check_nonnegative
    n = len(rel.names)
    pending = None
    for name,domain,p in bounds_obligations(rel,spec,v):
        try:
            bad = check_nonnegative(domain,p)
        except PolynomialLimit as exc:
            # An unresolved capacity precondition prevents a validity claim.
            if name == "capacity": raise
            pending = exc
            continue
        if bad is None: continue
        original = bad.move_dims(isl.dim_type.param,0,isl.dim_type.set,0,n)
        if name == "capacity":
            raise InvalidInstance("capacity must be nonnegative",rel.sample(original)[0])
        return original
    if pending: raise pending
    return None


def check_relations(rel, spec, names, masks_only):
    from .point import PointView
    from .oracle import expr
    action = spec["check"]
    specs = [spec[name] for name in names]
    views = [view(rel,s) for s in specs]
    v, first_spec = views[0], specs[0]

    def failure(reason, points, kind):
        params, coords = rel.sample(points)
        witness = {"parameters":params}
        source = PointView(first_spec,params)
        def read(table, idx):
            val = table.read(tuple(idx))
            return {"index":idx,"read":None if val is None else {"storage":val[0],"element":val[1]}}
        if kind == "shape":
            right = PointView(specs[1],params)
            if len(source.shape) != len(right.shape):
                witness.update(left_rank=len(source.shape),right_rank=len(right.shape))
            else:
                witness.update(left_shape=list(source.shape),right_shape=list(right.shape))
        else:
            n = len(v.shape)
            witness["first"] = read(source,coords[:n])
            if action == "equivalent":
                witness["second"] = read(PointView(specs[1],params),coords[:n])
            elif action == "injective":
                witness["second"] = read(source,coords[n:])
            else:
                witness["capacity"] = expr(spec["capacity"],params)
        return {"status":"refuted","reason":reason,"witness":witness}

    reason = action
    if action == "equivalent":
        w, second_spec = views[1], specs[1]
        if len(v.shape) != len(w.shape):
            return failure("rank mismatch",rel.params,"shape")
        if not v.box.is_equal(w.box):
            diff = v.box.subtract(w.box).union(w.box.subtract(v.box))
            return failure("shape mismatch",diff,"shape")
        live, other = v.forward.range(), w.forward.range()
        if not live.is_equal(other):
            diff = live.subtract(other).union(other.subtract(live))
            return failure("mask mismatch",diff,"index")
        if masks_only:
            reason = "shape and live mask"
        elif not live.is_empty():
            if first_spec.get("storage","tensor") != second_spec.get("storage","tensor"):
                return failure("storage mismatch",live,"index")
            # For identically shaped dense roots with identical offsets, equal
            # addresses iff all root coordinates agree (mixed radix).
            common_dense = ("strides" not in first_spec and "strides" not in second_spec
                            and first_spec["shape"] == second_spec["shape"]
                            and first_spec.get("offset",0) == second_spec.get("offset",0))
            if common_dense:
                a,b = v.forward.reverse(), w.forward.reverse()
                reason = "equivalent via common dense root"
            else:
                try:
                    a,b = (address_map(rel,s,u) for s,u in zip(specs,views,strict=True))
                except OutsideFragment:
                    bad = polynomial_address_mismatch(rel,specs,views)
                    if bad is not None: return failure("address mismatch",bad,"index")
                    return {"status":"proved","reason":"address polynomial identity over live roots"}
            if not a.is_equal(b):
                return failure("address mismatch",a.subtract(b).union(b.subtract(a)).domain(),"index")
    elif action == "in_bounds":
        try:
            cap = term(spec["capacity"])
            rel.require([f"{cap} >= 0"],"capacity must be nonnegative")
            accesses = address_map(rel,first_spec,v)
        except OutsideFragment:
            bad = polynomial_bounds(rel,spec,v)
            if bad is not None: return failure("out-of-bounds element",bad,"index")
            return {"status":"proved","reason":"polynomial bounds on live roots"}
        outside = accesses.subtract_range(rel.set(["a"],[f"0 <= a < {cap}"]))
        if not outside.is_empty():
            return failure("out-of-bounds element",outside.domain(),"index")
    else:
        try:
            accesses = (v.forward.reverse() if "strides" not in first_spec
                        else address_map(rel,first_spec,v))
        except OutsideFragment:
            from .poly_alias import check_alias
            bad,detail = check_alias(rel,first_spec,v)
            if bad is not None: return failure("two live indices alias",bad,"index")
            return dict(status="proved",**detail)
        if not accesses.is_injective():
            shared = accesses.apply_range(accesses.reverse())
            pairs = shared.intersect(isl.Map.lex_lt(v.box.space))
            return failure("two live indices alias",pairs.wrap().flatten(),"index")
    return {"status":"proved","reason":reason}


def verify_polyhedral(spec, *, masks_only=False, max_operations=2_000_000):
    action = spec.get("check")
    if action not in ("equivalent","in_bounds","injective"):
        return {"status":"unsupported","reason":"this backend handles element-level view checks"}
    if masks_only and action != "equivalent":
        raise SpecError("mask projection requires an equivalence query")
    if type(max_operations) is not int or max_operations < 1:
        raise SpecError("max_operations must be a positive integer")
    names = ["left","right"] if action == "equivalent" else ["layout"]
    fields(spec, ["check",*names,*(["capacity"] if action=="in_bounds" else [])],["parameters","where"])
    syntax = Investigation(spec.get("parameters",{}),1,spec.get("where",[]))
    for name in names: compile_layout(spec[name],syntax.env)
    if action == "in_bounds":
        from .layout import expression
        expression(spec["capacity"],syntax.env)
    try:
        rel = Relations(spec,max_operations)
        result = check_relations(rel,spec,names,masks_only)
    except InvalidInstance as e:
        result = {"status":"invalid","reason":e.reason,"witness":e.sample}
    except PolynomialLimit as e:
        result = {"status":"unknown","reason":str(e)}
    except OutsideFragment as e:
        result = {"status":"unsupported","reason":str(e)}
    except isl.Error as e:
        if "maximal number of operations exceeded" not in str(e): raise
        result = {"status":"unknown","reason":"ISL operation limit"}
    return dict(result,property="same_mask" if masks_only else action)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("--masks-only",action="store_true")
    p.add_argument("--max-operations",type=int,default=2_000_000)
    args = p.parse_args()
    result = verify_polyhedral(json.loads(args.spec.read_text()),masks_only=args.masks_only,
                               max_operations=args.max_operations)
    print(json.dumps(result,indent=2))
    return {"proved":0,"refuted":1,"invalid":2,"unsupported":3,"unknown":3}[result["status"]]


if __name__ == "__main__":
    raise SystemExit(main())
