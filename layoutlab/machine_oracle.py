"""Concrete single-lane execution with exact integers and explicit faults.

This interpreter has no Z3 or compiler dependency. It runs already parsed
programs for differential tests and verifies machine counterexample traces.
"""
from .oracle import check_domain, replay_view


class ArithmeticFault(Exception):
    def __init__(self, site, reason, **details):
        self.site, self.reason, self.details = site, reason, details
        super().__init__(f"{site}: {reason}")


def evaluate(instructions, params, index):
    values, types = {}, {}
    def read(register, label):
        if register not in values:
            raise ArithmeticFault(site, label)
        return values[register]

    for ins in instructions:
        site, op = ins["id"], ins["op"]
        if "when" in ins and not read(ins["when"],"guard unavailable"):
            continue
        dtype = ins.get("type")
        def arg(key):
            return read(ins[key],f"operand {key} unavailable")
        def represent(candidate, reason, **details):
            bits = int(dtype[1:])
            lo = -(1 << (bits-1)) if dtype[0]=="i" else 0
            if not lo <= candidate < lo+(1 << bits):
                raise ArithmeticFault(site, reason, **details)
            return candidate

        if op in {"const","coord","param"}:
            if op=="const": value = ins["value"]
            elif op=="coord": value = index[ins["axis"]]
            else: value = params[ins["parameter"]]
            if dtype!="bool": represent(value,"unrepresentable input",value=value)
        elif op=="select":
            name = ins["yes"] if arg("cond") else ins["no"]
            value = read(name,"selected operand unavailable")
            dtype = types[name]
        elif op=="not":
            value,dtype = not arg("arg"), "bool"
        elif op=="cast":
            value = arg("arg")
            if dtype[0]=="u": value &= (1 << int(dtype[1:]))-1
            else: represent(value,"unrepresentable signed conversion",value=value)
        else:
            a,b = arg("a"),arg("b")
            dtype = types[ins["a"]]
            if op in {"lt","le","eq","and","or"}:
                value = {"lt":a<b,"le":a<=b,"eq":a==b,"and":a and b,"or":a or b}[op]
                dtype = "bool"
            else:
                if op in {"div","rem"}:
                    if b==0: raise ArithmeticFault(site,"zero divisor",a=a,b=b)
                    if dtype[0]=="i" and a==-(1 << (int(dtype[1:])-1)) and b==-1:
                        raise ArithmeticFault(site,"unrepresentable quotient",a=a,b=b)
                    q = abs(a)//abs(b)
                    if (a<0) != (b<0): q = -q
                    value = q if op=="div" else a-q*b
                else:
                    value = {"add":lambda:a+b,"sub":lambda:a-b,"mul":lambda:a*b}[op]()
                if dtype[0]=="u": value &= (1 << int(dtype[1:]))-1
                else: represent(value,"signed arithmetic overflow",a=a,b=b,mathematical=value)
        values[site],types[site] = value,dtype
    return values


def output(values, key, site):
    if key not in values:
        raise ArithmeticFault(site,"unavailable output")
    return values[key]


def execute(program, params, index):
    values=evaluate(program["instructions"],params,index)
    if not output(values,program["live"],"output.live"):
        return None
    return output(values,program["element"],"output.element")


def geometry_shape(program, params):
    values=evaluate(program["instructions"],params,[])
    return [output(values,name,f"output.shape.{i}") for i,name in enumerate(program["shape"])]


def ideal_at(layout, params, index):
    view = replay_view(layout,params)
    if (len(index)!=len(view.shape) or any(type(i) is not int or not 0<=i<n for i,n in zip(index,view.shape))):
        raise ValueError("Index outside logical output box")
    read = view.read(index)
    return None if read is None else read[1]


def replay_lowering(spec,witness):
    params = witness["parameters"]
    check_domain(spec,params)
    try:
        if witness.get("phase")=="geometry":
            actual=geometry_shape(spec["geometry"],params)
            expected=list(replay_view(spec["layout"],params).shape)
            return actual!=expected and witness.get("actual_shape")==actual and witness.get("expected_shape")==expected
        index=witness["index"]
        expected=ideal_at(spec["layout"],params,index)
        actual = execute(spec["program"],params,index)
    except ArithmeticFault as fault:
        return (fault.site==witness.get("site") and fault.reason==witness.get("fault")
                and fault.details==witness.get("details"))
    return ("expected" in witness and "actual" in witness and expected!=actual
            and expected==witness["expected"] and actual==witness["actual"])
