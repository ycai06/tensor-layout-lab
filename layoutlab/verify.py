"""Discharge preconditions before searching for a violating logical index."""
from dataclasses import dataclass
import z3

from .layout import compile_layout, domain, expression, fields, SpecError


@dataclass
class Result:
    status: str
    reason: str
    witness: dict | None
    queries: list


class Investigation:
    def __init__(self, parameters, timeout_ms, where=()):
        if type(timeout_ms) is not int or timeout_ms < 1:
            raise SpecError("timeout_ms must be a positive integer")
        self.env, self.constraints = domain(parameters)
        if not isinstance(where,(tuple,list)):
            raise SpecError("where must be an array of parameter comparisons")
        for clause in where:
            if not isinstance(clause,list) or len(clause) != 3 or clause[0] not in ("<","<=","="):
                raise SpecError("Expected [comparison, lhs, rhs] in where")
            op,a,b = clause
            a,b = expression(a,self.env),expression(b,self.env)
            self.constraints.append({"<":a<b,"<=":a<=b,"=":a==b}[op])
        self.restricted = bool(where)
        self.timeout = timeout_ms
        self.queries = []

    def check_domain(self):
        model = self.search("domain_nonempty",z3.BoolVal(True))
        if isinstance(model,Result):
            return model
        if model is None:
            return self.result("invalid","parameter constraints admit no instance")
        self.domain_witness = self.witness(model)
        return None

    def validate(self, conditions):
        if self.restricted:
            result = self.check_domain()
            if result is not None: return result
        m = self.search("well_formed",z3.Not(z3.And(*(c for _,c in conditions))))
        if isinstance(m,Result) or m is None: return m
        failed=[msg for msg,c in conditions if z3.is_false(m.eval(c,model_completion=True))]
        return self.result("invalid","; ".join(failed),self.witness(m))

    def search(self, name, violation):
        solver = z3.Solver()
        solver.set(timeout=self.timeout)
        solver.add(*self.constraints, violation)
        outcome = solver.check()
        self.queries.append({"name":name,"outcome":str(outcome),"smt2":solver.to_smt2()})
        if outcome == z3.unknown:
            return self.result("unknown",name + ": " + solver.reason_unknown())
        if outcome == z3.sat:
            return solver.model()
        return None

    def result(self,status,reason,witness=None):
        return Result(status,reason,witness,self.queries)

    def witness(self, model):
        return {"parameters":{n:number(model,v) for n,v in self.env.items()}}


def number(model, x):
    return model.eval(x,model_completion=True).as_long()


def coordinates(label, shape):
    xs = [z3.Int(f"{label}_{i}") for i in range(len(shape))]
    valid = z3.And(*(z3.And(x >= 0, x < n) for x,n in zip(xs,shape,strict=True)))
    return xs, valid


def access(model, layout, xs):
    live, address = layout.index(xs)
    if not z3.is_true(model.eval(live,model_completion=True)):
        return {"index":[number(model,x) for x in xs],"read":None}
    return {"index":[number(model,x) for x in xs],
            "read":{"storage":layout.storage,"element":number(model,address)}}


def verify(spec, timeout_ms=3000):
    if not isinstance(spec,dict): raise SpecError("Expected an object")
    action = spec.get("check")
    if action=="reshape_view":
        from .reshape import verify_reshape
        return verify_reshape(spec,timeout_ms)
    if action=="paged_append":
        from .paged import verify_paged
        return verify_paged(spec,timeout_ms)
    if action=="partition":
        from .partition import verify_partition
        return verify_partition(spec,timeout_ms)
    if action in ("byte_bounds","byte_disjoint","byte_unique","byte_aligned"):
        from .footprint import verify_footprint
        return verify_footprint(spec,timeout_ms)
    if action == "lowering":
        from .machine import verify_lowering
        return verify_lowering(spec, timeout_ms)
    if action == "equivalent":
        names, extras = ("left","right"), []
    elif action == "in_bounds":
        names, extras = ("layout",), ["capacity"]
    elif action == "injective":
        names, extras = ("layout",), []
    else:
        raise SpecError("check must be equivalent, in_bounds, injective, or lowering")
    fields(spec,["check",*names,*extras],["parameters","where"])
    run = Investigation(spec.get("parameters",{}),timeout_ms,spec.get("where",[]))
    layouts = [compile_layout(spec[k],run.env) for k in names]
    conditions = [(f"{side}: {msg}",cond) for side,l in zip(names,layouts,strict=True)
                  for msg,cond in l.requirements]
    if action == "in_bounds":
        capacity = expression(spec["capacity"],run.env)
        conditions.append(("capacity >= 0", capacity >= 0))
    validation=run.validate(conditions)
    if validation is not None: return validation
    left = layouts[0]
    xs, domain_x = coordinates("index",left.shape)
    live, addr = left.index(xs)
    if action == "equivalent":
        right = layouts[1]
        if len(left.shape) != len(right.shape):
            witness = getattr(run,"domain_witness",{"parameters":{k:r[0] for k,r in spec.get("parameters",{}).items()}})
            return run.result("refuted","rank mismatch",dict(witness,left_rank=len(left.shape),right_rank=len(right.shape)))
        mismatch = z3.Or(*(a != b for a,b in zip(left.shape,right.shape,strict=True)))
        m = run.search("shape",mismatch)
        if isinstance(m,Result): return m
        if m is not None:
            return run.result("refuted","shape mismatch",dict(run.witness(m),
                              left_shape=[number(m,x) for x in left.shape],right_shape=[number(m,x) for x in right.shape]))
        other, dest = right.index(xs)
        violation = z3.And(domain_x,z3.Or(live != other,
                           z3.And(live,other,z3.Or(left.storage != right.storage,addr != dest))))
    elif action == "in_bounds":
        violation = z3.And(domain_x,live,z3.Or(addr < 0,addr >= capacity))
    else:
        ys, domain_y = coordinates("second_index",left.shape)
        live_y, addr_y = left.index(ys)
        different = z3.Or(*(x != y for x,y in zip(xs,ys,strict=True)))
        violation = z3.And(domain_x,domain_y,live,live_y,different,addr == addr_y)
    m = run.search(action,violation)
    if isinstance(m,Result): return m
    if m is None: return run.result("proved",action)
    witness = run.witness(m)
    witness["first"] = access(m,left,xs)
    if action == "equivalent":
        witness["second"] = access(m,right,xs)
        reason = "mask mismatch" if None in [witness["first"]["read"],witness["second"]["read"]] else "address mismatch"
    elif action == "in_bounds":
        witness["capacity"] = number(m,capacity)
        reason = "out-of-bounds element"
    else:
        witness["second"] = access(m,left,ys)
        reason = "two live indices alias"
    return run.result("refuted",reason,witness)
