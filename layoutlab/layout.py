"""An integer, element-addressed model of predicated tensor views."""
from dataclasses import dataclass
from functools import reduce
from operator import mul
import re

import z3


class SpecError(ValueError):
    pass


def integer(value, label):
    if type(value) is not int:
        raise SpecError(f"{label} must be an integer")
    return value


def product(xs):
    return reduce(mul, xs, 1)


def fields(obj, required, optional=()):
    if not isinstance(obj, dict):
        raise SpecError("Expected an object")
    missing = set(required) - obj.keys()
    extra = obj.keys() - set(required) - set(optional)
    if extra or missing:
        raise SpecError(f"Unexpected fields {sorted(extra)}; missing {sorted(missing)}")


def expression(value, env):
    if type(value) is int:
        return z3.IntVal(value)
    if isinstance(value, str) and value in env:
        return env[value]
    if isinstance(value, list) and len(value) == 3:
        op, a, b = value
        a, b = expression(a, env), expression(b, env)
        if op == "+": return a + b
        if op == "-": return a - b
        if op == "*": return a * b
    raise SpecError(f"Invalid dimension expression {value!r}")


def domain(parameters):
    if not isinstance(parameters, dict):
        raise SpecError("parameters must map names to [min,max] intervals")
    env, constraints = {}, []
    for name, bounds in parameters.items():
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
            raise SpecError("Invalid parameter name")
        if not isinstance(bounds, list) or len(bounds) != 2:
            raise SpecError(f"Invalid interval for {name}")
        lo, hi = bounds
        integer(lo, name)
        if hi is not None and integer(hi, name) < lo:
            raise SpecError(f"Empty interval for {name}")
        symbol = env[name] = z3.Int("param_" + name)
        constraints.append(symbol >= lo)
        if hi is not None:
            constraints.append(symbol <= hi)
    return env, constraints


@dataclass
class Stage:
    kind: str
    before: tuple
    args: tuple


@dataclass
class Layout:
    shape: tuple
    strides: tuple
    offset: object
    storage: str
    stages: list
    requirements: list

    def index(self, coordinates):
        coords = list(coordinates)
        guards = []
        for stage in reversed(self.stages):
            kind, before, args = stage.kind, stage.before, stage.args
            if kind == "mask":
                axes,predicate = args
                pairs=[(a,z3.IntVal(x) if type(x) is int else x) for a,x in zip(axes,coords,strict=True)]
                guards.append(z3.substitute(predicate,*pairs))
                continue
            if kind == "permute":
                coords = [coords[args.index(i)] for i in range(len(args))]
                continue
            axis = args[0]
            x = coords[axis]
            if kind == "tile":
                coord = x * args[1] + coords[axis+1]
                guards.append(coord < before[axis])
                coords[axis:axis+2] = [coord]
            elif kind == "merge":
                width = before[axis+1]
                coords[axis:axis+1] = [x / width, x % width]
            elif kind == "pad":
                coords[axis] = x - args[1]
                guards.extend([coords[axis] >= 0, coords[axis] < before[axis]])
            elif kind == "slice":
                coords[axis] = args[1] + args[2] * x
            elif kind == "broadcast":
                coords[axis] = z3.IntVal(0)
            elif kind == "swizzle":
                _, source, bits = args
                # Replace the low bits by XOR; preserve higher destination bits.
                size = 1 << bits
                low = z3.BV2Int(z3.Int2BV(x,bits) ^ z3.Int2BV(coords[source],bits))
                coords[axis] = x - x % size + low
        address = self.offset + sum(c*s for c,s in zip(coords,self.strides,strict=True))
        return z3.simplify(z3.And(*guards)), z3.simplify(address)


def compile_layout(spec, env):
    fields(spec, ["shape"], ["strides","offset","storage","ops"])
    def expr(x): return expression(x,env)
    if not isinstance(spec["shape"],list) or not spec["shape"]:
        raise SpecError("Expected a nonempty shape")
    shape = list(map(expr,spec["shape"]))
    requirements = [(f"root extent {i} is positive", n > 0) for i,n in enumerate(shape)]
    if "strides" in spec:
        if not isinstance(spec["strides"],list) or len(spec["strides"]) != len(shape):
            raise SpecError("Root stride count must match rank")
        strides = list(map(expr,spec["strides"]))
    else:
        strides = [product(shape[i+1:]) for i in range(len(shape))]
    storage = spec.get("storage","tensor")
    if not isinstance(storage,str) or not storage:
        raise SpecError("storage must name a buffer")
    stages = []
    formats = {"tile":["axis","size"], "merge":["axis"], "pad":["axis","left","right"],
               "slice":["axis","start","step","count"], "broadcast":["axis","size"],
               "swizzle":["axis","source","bits"], "permute":["order"], "mask":["predicate"]}
    ops = spec.get("ops",[])
    if not isinstance(ops,list):
        raise SpecError("ops must be a list")
    for i, op in enumerate(ops):
        kind = op.get("op") if isinstance(op,dict) else None
        if not isinstance(kind,str) or kind not in formats:
            raise SpecError(f"Unknown operation at {i}")
        fields(op,["op",*formats[kind]])
        before = tuple(shape)
        def require(reason, condition):
            requirements.append((f"stage {i} {kind}: {reason}",condition))
        if kind == "mask":
            from .predicate import compile_predicate
            axes=tuple(z3.Int(f"mask_axis_{j}") for j in range(len(shape)))
            args=(axes,compile_predicate(op["predicate"],env,axes))
        elif kind == "permute":
            order = op["order"]
            if (not isinstance(order,list) or any(type(v) is not int for v in order)
                    or sorted(order) != list(range(len(shape)))):
                raise SpecError("Malformed permutation")
            args = tuple(order)
            shape = [shape[j] for j in order]
        else:
            a = integer(op["axis"],"axis")
            if not 0 <= a < len(shape):
                raise SpecError("Axis out of range")
            n = shape[a]
            if kind == "tile":
                size = integer(op["size"],"tile size")
                if size < 1: raise SpecError("Tile size must be positive")
                shape[a:a+1] = [(n+size-1)/size, z3.IntVal(size)]
                args = (a,size)
            elif kind == "merge":
                if a+1 == len(shape): raise SpecError("Merge needs an adjacent axis")
                shape[a:a+2] = [n*shape[a+1]]
                args = (a,)
            elif kind == "pad":
                left,right = expr(op["left"]),expr(op["right"])
                require("nonnegative padding",z3.And(left >= 0,right >= 0))
                shape[a] = left+n+right
                args = (a,left)
            elif kind == "slice":
                start,step,count = map(expr,(op["start"],op["step"],op["count"]))
                last = start + step*(count-1)
                require("valid nonempty strided slice",z3.And(step != 0,count > 0,start >= 0,
                                                            start < n,last >= 0,last < n))
                shape[a] = count
                args = (a,start,step)
            elif kind == "broadcast":
                size = expr(op["size"])
                require("singleton source and positive target",z3.And(n==1,size>0))
                shape[a] = size
                args = (a,)
            else:
                source,bits = integer(op["source"],"source"),integer(op["bits"],"bits")
                if not 0 <= source < len(shape) or source == a or not 1 <= bits <= 32:
                    raise SpecError("Invalid XOR source axis or bit count")
                require("destination consists of complete XOR blocks",n % (1 << bits) == 0)
                args = (a,source,bits)
        stages.append(Stage(kind,before,args))
    return Layout(tuple(map(z3.simplify,shape)),tuple(strides),expr(spec.get("offset",0)),
                  storage,stages,requirements)
