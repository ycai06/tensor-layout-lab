"""Check actual PTX execution traces against guarded layout contracts."""
from itertools import combinations
import z3

from .ptx import Executor
from .ptx_contract import build


def identity(event):
    return event.kind,event.address.base,event.width


def partition_error(paths):
    conds = [p.condition for p in paths]
    return z3.Or(z3.Not(z3.Or(*conds)),*(z3.And(a,b) for a,b in combinations(conds,2)))


def obligations(actual,spec,capacities,spans):
    bad = {k:[] for k in ("event_sequence","byte_offsets","stored_values","alignment","bounds","row_span_conditions")}
    for path in actual:
        for e in path.events:
            ptr = e.address
            bad["alignment"].append(z3.And(path.condition,ptr.offset & (e.width-1)!=0))
            cap = capacities[ptr.base]
            bad["row_span_conditions"].append(z3.And(path.condition,z3.Not(spans[ptr.base].covers(e,cap))))
            # Subtract width from the capacity after checking it, to also handle wraparound.
            bad["bounds"].append(z3.And(path.condition,z3.Or(z3.ULT(cap,e.width),z3.UGT(ptr.offset,cap-e.width))))
        for expected in spec:
            region = z3.And(path.condition,expected.condition)
            if tuple(map(identity,path.events)) != tuple(map(identity,expected.events)):
                bad["event_sequence"].append(region)
                continue
            paired = list(zip(path.events,expected.events,strict=True))
            addresses = z3.And(*(a.address.offset == b.address.offset for a,b in paired))
            bad["byte_offsets"].append(z3.And(region,z3.Not(addresses)))
            different = [wa!=wb for a,b in paired if a.kind=="write" for wa,wb in zip(a.words,b.words,strict=True)]
            if different:
                bad["stored_values"].append(z3.And(region,addresses,z3.Or(*different)))
    return {"trace_partition":z3.Or(partition_error(actual),partition_error(spec)),
            **{k:z3.Or(*terms) for k,terms in bad.items()}}


def different_output(actual,expected):
    conditions=[]
    for path in actual:
        for ref in expected:
            a=[e for e in path.events if e.kind=="write"]
            b=[e for e in ref.events if e.kind=="write"]
            if list(map(identity,a))!=list(map(identity,b)):
                changed=z3.BoolVal(True)
            else:
                changed=z3.Or(*(e.address.offset!=f.address.offset for e,f in zip(a,b)),
                              *(u!=v for e,f in zip(a,b) for u,v in zip(e.words,f.words)))
            conditions.append(z3.And(path.condition,ref.condition,changed))
    return z3.Or(*conditions)


def describe(paths,model):
    def number(v):
        return model.eval(v,model_completion=True).as_long()
    active = [p for p in paths if z3.is_true(model.eval(p.condition,model_completion=True))]
    return [[dict(kind=e.kind,base=e.address.base,byte=number(e.address.offset),
                  words=[number(w) for w in e.words]) for e in p.events] for p in active]


def verify(kernel,variant="original",timeout_ms=5000,check_bounds=True):
    contract = build(kernel.name,variant)
    paths = Executor(kernel,contract.arguments,contract.special).paths()
    bad = obligations(paths,contract.traces,contract.capacities,contract.spans)
    if not check_bounds:
        del bad["bounds"]
    outcomes,queries = {},{}
    for key,violation in [("nonempty",z3.BoolVal(True)),*bad.items()]:
        solver=z3.Solver()
        solver.set(timeout=timeout_ms)
        solver.add(*contract.domain,z3.simplify(violation))
        result=solver.check()
        queries[key]=solver.to_smt2()
        info={"result":str(result)}
        if result==z3.unknown:
            info["reason"]=solver.reason_unknown()
        elif result==z3.sat and key!="nonempty":
            # Try a smaller reachable launch while preserving the full-domain query.
            solver.push()
            solver.add(*(z3.ULE(contract.variables[k],n) for k,n in (("rows",9),("cols",40),("pitch",48))))
            solver.add(different_output(paths,contract.traces))
            if solver.check()==z3.sat:
                model=solver.model()
            else:
                solver.pop()
                if solver.check()!=z3.sat:
                    raise RuntimeError("Full-domain witness lost")
                model=solver.model()
            info["witness"]={"inputs":{k:model.eval(x,model_completion=True).as_long()
                                       for k,x in contract.variables.items()},
                             "ptx":describe(paths,model),"contract":describe(contract.traces,model)}
        outcomes[key]=info
    return {"entry":kernel.name,"variant":variant,"instructions":len(kernel.code),
            "paths":len(paths),"checks":outcomes},queries


def matches(paths,record):
    if len(record)!=1:
        return z3.BoolVal(False)
    observations=record[0]
    options=[]
    for p in paths:
        if len(p.events)!=len(observations):
            continue
        facts=[p.condition]
        for e,o in zip(p.events,observations):
            if set(o)!={"kind","base","byte","words"} or (e.kind,e.address.base)!=(o["kind"],o["base"]):
                break
            if type(o["byte"]) is not int or not 0<=o["byte"]<2**64 or len(o["words"])!=len(e.words):
                break
            if any(type(w) is not int or not 0<=w<2**32 for w in o["words"]):
                break
            facts.append(e.address.offset==o["byte"])
            facts.extend(a==b for a,b in zip(e.words,o["words"],strict=True))
        else:
            options.append(z3.And(*facts))
    return z3.Or(*options)


def replay_witness(kernel,variant,check,witness,timeout_ms=3000):
    contract=build(kernel.name,variant)
    paths=Executor(kernel,contract.arguments,contract.special).paths()
    inputs=witness["inputs"]
    if set(inputs)!=set(contract.variables):
        return False
    solver=z3.Solver()
    solver.set(timeout=timeout_ms)
    for k,v in contract.variables.items():
        n=inputs[k]
        if type(n) is not int or not 0<=n<2**v.size():
            return False
        solver.add(v==n)
    solver.add(*contract.domain,obligations(paths,contract.traces,contract.capacities,contract.spans)[check],
               matches(paths,witness["ptx"]),matches(contract.traces,witness["contract"]))
    return solver.check()==z3.sat
