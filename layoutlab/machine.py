"""Check a typed, guarded integer program against an ideal layout.

Input bindings and signed conversions require representability. Unsigned
conversions and arithmetic reduce modulo 2**width. Numeric operators have
same-type operands. Each instruction's optional 'when' names a prior bool.
"""
from dataclasses import dataclass
import re

import z3

from .layout import SpecError, compile_layout, fields, integer
from .verify import Investigation, Result, access, coordinates, number


TYPES = {"bool", "i32", "u32", "i64", "u64"}


def limits(dtype):
    width = int(dtype[1:])
    if dtype[0] == "u":
        return 0, 2**width - 1
    return -(2**(width-1)), 2**(width-1) - 1


@dataclass
class Register:
    dtype: str
    value: object
    ready: object


@dataclass
class Fault:
    site: str
    reason: str
    condition: object
    details: dict


class Encoder:
    def __init__(self, env, indices):
        self.env = env
        self.indices = indices
        self.regs = {}
        self.faults = []

    def lookup(self, name, dtype=None):
        if not isinstance(name, str) or name not in self.regs:
            raise SpecError(f"Unknown or forward register reference {name!r}")
        reg = self.regs[name]
        if dtype is not None and dtype != reg.dtype:
            raise SpecError(f"Register {name} must have type {dtype}")
        return reg

    def instruction(self, ins):
        if not isinstance(ins, dict):
            raise SpecError("Expected an instruction object")
        op = ins.get("op")
        signatures = {"coord":["axis","type"], "param":["parameter","type"], "const":["value","type"],
                      "cast":["arg","type"], "not":["arg"], "select":["cond","yes","no"]}
        binary = {"add","sub","mul","div","rem","eq","lt","le","and","or"}
        if not isinstance(op, str) or op not in {*signatures, *binary}:
            raise SpecError(f"Unknown machine operation {op!r}")
        fields(ins, ["id","op",*signatures.get(op,["a","b"])], ["when"])
        name = ins["id"]
        if (not isinstance(name,str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",name)
                or name in self.regs):
            raise SpecError(f"Invalid or duplicate register name {name!r}")
        dtype = ins.get("type")
        if "type" in ins and (not isinstance(dtype,str) or dtype not in TYPES):
            raise SpecError(f"Invalid register type {dtype!r}")
        execute = z3.BoolVal(True)
        def fault(reason, condition, **details):
            self.faults.append(Fault(name,reason,z3.And(execute,condition),details))

        if "when" in ins:
            pred = self.lookup(ins["when"], "bool")
            fault("guard unavailable", z3.Not(pred.ready))
            execute = z3.And(pred.ready, pred.value)
        def operand(key, required=None):
            reg = self.lookup(ins[key], required)
            fault(f"operand {key} unavailable", z3.Not(reg.ready))
            return reg

        if op in {"coord", "param", "const"}:
            if op == "coord":
                axis = integer(ins["axis"], "coordinate axis")
                if not 0 <= axis < len(self.indices):
                    raise SpecError("Coordinate axis out of range")
                value = self.indices[axis]
            elif op == "param":
                param = ins["parameter"]
                if not isinstance(param,str) or param not in self.env:
                    raise SpecError("Unknown input parameter")
                value = self.env[param]
            elif dtype == "bool":
                if type(ins["value"]) is not bool:
                    raise SpecError("Expected a boolean literal")
                value = z3.BoolVal(ins["value"])
            else:
                value = z3.IntVal(integer(ins["value"], "integer constant"))
            if dtype == "bool" and op != "const":
                raise SpecError("Coordinates and parameters are integers")
            if dtype != "bool":
                lo, hi = limits(dtype)
                fault("unrepresentable input",z3.Or(value < lo,value > hi),value=value)
        elif op == "select":
            pred = operand("cond","bool")
            yes, no = self.lookup(ins["yes"]), self.lookup(ins["no"])
            if yes.dtype != no.dtype:
                raise SpecError("Select branches must have identical types")
            dtype = yes.dtype
            fault("selected operand unavailable",z3.Not(z3.If(pred.value,yes.ready,no.ready)))
            value = z3.If(pred.value,yes.value,no.value)
        elif op == "not":
            value, dtype = z3.Not(operand("arg","bool").value), "bool"
        elif op == "cast":
            arg = operand("arg")
            if dtype == "bool" or arg.dtype == "bool":
                raise SpecError("Numeric casts require numeric operands and destination")
            value = arg.value
            lo, hi = limits(dtype)
            if dtype[0] == "i":
                fault("unrepresentable signed conversion",z3.Or(value < lo,value > hi),value=value)
            else:
                value = value % (hi+1)
        else:
            left = operand("a")
            right = operand("b",left.dtype)
            a,b,dtype = left.value,right.value,left.dtype
            if op in {"and","or"}:
                if dtype != "bool":
                    raise SpecError("Logical operators require booleans")
                value = (z3.And if op == "and" else z3.Or)(a,b)
            elif op == "eq":
                dtype, value = "bool", a == b
            elif dtype == "bool":
                raise SpecError(f"{op} requires numeric operands")
            elif op in {"le","lt"}:
                dtype, value = "bool", a <= b if op == "le" else a < b
            else:
                lo,hi = limits(dtype)
                if op in {"div","rem"}:
                    fault("zero divisor",b == 0,a=a,b=b)
                    if dtype[0] == "i":
                        fault("unrepresentable quotient",z3.And(a == lo,b == -1),a=a,b=b)
                        magnitude = z3.Abs(a) / z3.Abs(b)
                        quotient = z3.If((a < 0) != (b < 0), -magnitude, magnitude)
                    else:
                        quotient = a / b
                    value = quotient if op == "div" else a - quotient * b
                else:
                    value = {"mul":lambda:a*b,"sub":lambda:a-b,"add":lambda:a+b}[op]()
                    if dtype[0] == "i":
                        fault("signed arithmetic overflow",z3.Or(value < lo,value > hi),
                              a=a,b=b,mathematical=value)
                    else:
                        value = value % (hi+1)
        # A fault anywhere earlier already refutes defined execution. After an
        # instruction's own arithmetic fault the symbolic value is immaterial.
        self.regs[name] = Register(dtype,z3.simplify(value),z3.simplify(execute))

    def body(self, program):
        if not isinstance(program["instructions"],list):
            raise SpecError("Expected an instruction array")
        for ins in program["instructions"]:
            self.instruction(ins)
    def encode_shape(self, program):
        fields(program,["instructions","shape"])
        self.body(program)
        if not isinstance(program["shape"],list) or not program["shape"]:
            raise SpecError("Geometry must have a nonempty list of extent registers")
        extents=[]
        for i,name in enumerate(program["shape"]):
            reg=self.lookup(name)
            if reg.dtype=="bool": raise SpecError("Iteration extents must be numeric")
            self.faults.append(Fault(f"output.shape.{i}","unavailable output",z3.Not(reg.ready),{}))
            extents.append(reg.value)
        return extents

    def encode(self, program):
        fields(program,["instructions","live","element"])
        self.body(program)
        live = self.lookup(program["live"], "bool")
        element = self.lookup(program["element"])
        if element.dtype == "bool":
            raise SpecError("Element output must be numeric")
        self.faults.append(Fault("output.live","unavailable output",z3.Not(live.ready),{}))
        self.faults.append(Fault("output.element","unavailable output",
                                 z3.And(live.ready,live.value,z3.Not(element.ready)),{}))
        return live.value, element.value


def execution_fault(run, query, enc, box, xs, phase=None):
    m = run.search(query,z3.And(box,z3.Or(*(f.condition for f in enc.faults))))
    if isinstance(m,Result):
        return m
    if m is None:
        return None
    first = next(f for f in enc.faults if z3.is_true(m.eval(f.condition,model_completion=True)))
    witness = dict(run.witness(m),site=first.site,fault=first.reason,
                   details={k:number(m,v) for k,v in first.details.items()})
    if phase is None:
        witness["index"]=[number(m,x) for x in xs]
    else:
        witness["phase"]=phase
    return run.result("refuted",first.reason,witness)


def verify_lowering(spec, timeout_ms):
    fields(spec,["check","layout","program"],["parameters","where","geometry"])
    run = Investigation(spec.get("parameters",{}),timeout_ms,spec.get("where",[]))
    ideal = compile_layout(spec["layout"],run.env)
    xs, box = coordinates("index",ideal.shape)
    source_live, source_addr = ideal.index(xs)
    enc = Encoder(run.env,xs)
    live, addr = enc.encode(spec["program"])
    if "geometry" in spec:
        host = Encoder(run.env,[])
        shape = host.encode_shape(spec["geometry"])
    validation=run.validate(ideal.requirements)
    if validation is not None: return validation
    if "geometry" in spec:
        result = execution_fault(run,"defined_geometry",host,z3.BoolVal(True),[],phase="geometry")
        if result is not None: return result
        mismatch = (z3.Or(*(a!=b for a,b in zip(ideal.shape,shape,strict=True)))
                    if len(ideal.shape)==len(shape) else z3.BoolVal(True))
        m = run.search("iteration_shape",mismatch)
        if isinstance(m,Result): return m
        if m is not None:
            return run.result("refuted","iteration shape mismatch",dict(run.witness(m),phase="geometry",
                       expected_shape=[number(m,n) for n in ideal.shape],actual_shape=[number(m,n) for n in shape]))
    result = execution_fault(run,"defined_execution",enc,box,xs)
    if result is not None: return result
    wrong = z3.Or(live != source_live,z3.And(live,source_live,addr != source_addr))
    m = run.search("lowering",z3.And(box,wrong))
    if isinstance(m,Result):
        return m
    if m is None:
        return run.result("proved","defined execution and matching live element offsets")
    actual = number(m,addr) if z3.is_true(m.eval(live,model_completion=True)) else None
    ref = access(m,ideal,xs)
    expected = ref["read"]["element"] if ref["read"] is not None else None
    return run.result("refuted","lowered read mismatch",
                      dict(run.witness(m),index=ref["index"],expected=expected,actual=actual))
