"""Exact schedules for a single warp's direct register-to-register shuffles.

Per round each source lane offers one original value and each destination
lane can select one offered value. Broadcast, local copies, retention, and
local register selection are free. Forwarding received values is outside
this primitive model. Distinct logical values are opaque indivisible words.
"""
from dataclasses import dataclass
from itertools import combinations

import z3


@dataclass(frozen=True)
class Warp:
    source: tuple
    destination: tuple

    def __post_init__(self):
        for name in ("source","destination"):
            rows=tuple(tuple(row) for row in getattr(self,name))
            if any(type(v) is not int or v<0 for row in rows for v in row):
                raise ValueError("Value identifiers must be nonnegative integers")
            object.__setattr__(self,name,rows)
        if not self.source or len(self.destination)!=len(self.source):
            raise ValueError("Source and destination require the same nonzero lane count")

    @property
    def lanes(self):
        return len(self.source)

    def demands(self):
        return [set(wanted)-set(have) for have,wanted in zip(self.source,self.destination,strict=True)]

    def owners(self):
        result={}
        for lane,row in enumerate(self.source):
            for v in set(row): result.setdefault(v,[]).append(lane)
        return result


def lower_bound(warp):
    demands=warp.demands()
    needed=set().union(*demands)
    owners=warp.owners()
    for lane,values in enumerate(demands):
        for v in sorted(values):
            if v not in owners: return None,{"unavailable":v,"lane":lane}
    lane=max(range(warp.lanes),key=lambda i:len(demands[i]))
    bound=len(demands[lane])
    witness={"receiver":lane,"values":sorted(demands[lane])}
    exclusive=[set() for _ in warp.source]
    for v in needed:
        if len(owners[v])==1: exclusive[owners[v][0]].add(v)
    for lane,values in enumerate(exclusive):
        if len(values)>bound:
            bound=len(values)
            witness={"exclusive_sender":lane,"values":sorted(values)}
    return bound,witness


def assignment_cut(warp,k):
    """Return a violated capacitated Hall set or None if all offers fit.

    An alternating search ends either at a free sender slot, or at a set of
    fully occupied senders whose neighborhood cannot accommodate its values.
    """
    owners=warp.owners()
    needed=sorted(set().union(*warp.demands()))
    assigned=[[] for _ in warp.source]
    for v in needed:
        visited_values=set()
        visited_lanes=set()
        def augment(value):
            if value in visited_values: return False
            visited_values.add(value)
            for s in owners.get(value,[]):
                if s in visited_lanes: continue
                visited_lanes.add(s)
                if len(assigned[s])<k:
                    assigned[s].append(value)
                    return True
                for i,old in enumerate(assigned[s]):
                    if augment(old):
                        assigned[s][i]=value
                        return True
            return False
        if not augment(v):
            if len(visited_values)<=k*len(visited_lanes):
                raise RuntimeError("Failed search did not produce a deficient neighborhood")
            return {"sender_set":sorted(visited_lanes),"values":sorted(visited_values)}
    return None


def bound_value(warp,witness):
    """Validate a lower-bound witness directly from the input rows."""
    values=witness["values"]
    if len(set(values))!=len(values): raise ValueError("Duplicate value in lower bound")
    needed=warp.demands()
    if "receiver" in witness:
        lane=witness["receiver"]
        if not 0<=lane<warp.lanes or not set(values)<=needed[lane]: raise ValueError("Invalid receiving-lane bound")
        return len(values)
    senders=([witness["exclusive_sender"]] if "exclusive_sender" in witness else witness["sender_set"])
    group=set(senders)
    if not group or len(group)!=len(senders) or any(not 0<=s<warp.lanes for s in group):
        raise ValueError("Invalid sender subset")
    if not set(values)<=set().union(*needed): raise ValueError("Bound includes an unrequested value")
    for v in values:
        origins={s for s,row in enumerate(warp.source) if v in row}
        if not origins or not origins<=group: raise ValueError("Value can originate outside the claimed sender set")
    return (len(values)+len(group)-1)//len(group)


def greedy_schedule(warp):
    demands=warp.demands()
    schedule=[]
    while any(demands):
        offers=[None]*warp.lanes
        reads=[None]*warp.lanes
        while True:
            best=None
            for sender,row in enumerate(warp.source):
                if offers[sender] is not None: continue
                for v in sorted(set(row)):
                    recipients=[d for d,wants in enumerate(demands) if reads[d] is None and v in wants]
                    if recipients and (best is None or len(recipients)>len(best[2])):
                        best=sender,v,recipients
            if best is None: break
            sender,v,recipients=best
            offers[sender]=v
            for d in recipients:
                reads[d]=sender
                demands[d].remove(v)
        if not any(v is not None for v in offers): raise ValueError("Unreachable shuffle demand")
        schedule.append({"offers":offers,"reads":reads})
    return schedule


def replay_schedule(warp,rounds,relay=False):
    held=[set(row) for row in warp.source]
    for step in rounds:
        offers,reads=step["offers"],step["reads"]
        if len(offers)!=warp.lanes or len(reads)!=warp.lanes: return False
        for lane,v in enumerate(offers):
            if v is not None and (type(v) is not int or v not in (held[lane] if relay else warp.source[lane])): return False
        for d,s in enumerate(reads):
            if s is None: continue
            if type(s) is not int or not 0<=s<warp.lanes or offers[s] is None: return False
            held[d].add(offers[s])
    return all(set(row)<=held[d] for d,row in enumerate(warp.destination))


def budget_query(warp,rounds,timeout_ms,relay=False):
    if relay: return relay_budget_query(warp,rounds,timeout_ms)
    demands=warp.demands()
    owners=warp.owners()
    needed=set().union(*demands)
    solver=z3.Solver()
    solver.set(timeout=timeout_ms)
    offers={}
    reads={}
    def at_most_one(values):
        # Pairwise clauses keep the archived query in standard Boolean SMT-LIB.
        solver.add(*(z3.Or(z3.Not(a),z3.Not(b)) for a,b in combinations(values,2)))
    for t in range(rounds):
        for lane,row in enumerate(warp.source):
            values=sorted(set(row)&needed)
            for v in values: offers[t,lane,v]=z3.Bool(f"offer_{t}_{lane}_{v}")
            at_most_one([offers[t,lane,v] for v in values])
        for d,ws in enumerate(demands):
            for v in sorted(ws):
                choice=reads[t,d,v]=z3.Bool(f"read_{t}_{d}_{v}")
                solver.add(z3.Implies(choice,z3.Or(*(offers[t,s,v] for s in owners.get(v,[])))))
            at_most_one([reads[t,d,v] for v in sorted(ws)])
    for d,ws in enumerate(demands):
        for v in sorted(ws):
            solver.add(z3.Or(*(reads[t,d,v] for t in range(rounds))))
    return solver,offers,reads


def relay_budget_query(warp,rounds,timeout_ms):
    # Values are opaque. A helper may receive an unrequested value to offer
    # it in a later round. Everyone observes the pre-round inventory.
    needed=sorted(set().union(*warp.demands()))
    solver=z3.Solver()
    solver.set(timeout=timeout_ms)
    held={(lane,v):z3.BoolVal(v in row) for lane,row in enumerate(warp.source) for v in needed}
    offers={}
    reads={}
    for t in range(rounds):
        for lane in range(warp.lanes):
            for v in needed:
                offer=offers[t,lane,v]=z3.Bool(f"offer_{t}_{lane}_{v}")
                solver.add(z3.Implies(offer,held[lane,v]))
                reads[t,lane,v]=z3.Bool(f"read_{t}_{lane}_{v}")
            for u,v in combinations(needed,2):
                solver.add(z3.Or(z3.Not(offers[t,lane,u]),z3.Not(offers[t,lane,v])),
                           z3.Or(z3.Not(reads[t,lane,u]),z3.Not(reads[t,lane,v])))
        for v in needed:
            available=z3.Or(*(offers[t,lane,v] for lane in range(warp.lanes)))
            for lane in range(warp.lanes):
                get=reads[t,lane,v]
                solver.add(z3.Implies(get,available))
                after=z3.Bool(f"held_{t+1}_{lane}_{v}")
                solver.add(after==z3.Or(held[lane,v],get))
                held[lane,v]=after
    for lane,ws in enumerate(warp.demands()):
        for v in sorted(ws): solver.add(held[lane,v])
    return solver,offers,reads


def extract(warp,rounds,offers,reads,model,relay=False):
    transcript=[{"offers":[None]*warp.lanes,"reads":[None]*warp.lanes} for _ in range(rounds)]
    for (t,s,v),var in offers.items():
        if z3.is_true(model.eval(var,model_completion=True)): transcript[t]["offers"][s]=v
    for (t,d,v),var in reads.items():
        if z3.is_true(model.eval(var,model_completion=True)):
            transcript[t]["reads"][d]=transcript[t]["offers"].index(v)
    if not replay_schedule(warp,transcript,relay): raise RuntimeError("Extracted invalid shuffle schedule")
    return transcript


def optimize(warp,timeout_ms=3000,relay=False):
    if type(timeout_ms) is not int or timeout_ms<=0: raise ValueError("Expected a positive query timeout")
    lower,reason=lower_bound(warp)
    if lower is None:
        return {"status":"impossible","witness":reason,"queries":[]}
    best=greedy_schedule(warp)
    if not replay_schedule(warp,best): raise RuntimeError("Invalid greedy schedule")
    original=len(best)
    high=original
    while lower<high:
        k=(lower+high-1)//2
        cut=assignment_cut(warp,k)
        if cut is None:
            high=k
        else:
            reason=cut
            lower=bound_value(warp,cut)
    queries=[]
    # Feasibility is monotone since an extra round may be idle. Preserve
    # the last proved lower bound when a search is inconclusive.
    while lower<len(best):
        k=(lower+len(best)-1)//2
        solver,offers,reads=budget_query(warp,k,timeout_ms,relay)
        answer=solver.check()
        q={"budget":k,"answer":str(answer),"smt2":solver.to_smt2()}
        queries.append(q)
        if answer==z3.unknown:
            q["reason"]=solver.reason_unknown()
            break
        if answer==z3.unsat:
            lower=k+1
        else:
            best=extract(warp,k,offers,reads,solver.model(),relay)
    return {"status":"optimal" if lower==len(best) else "bounded",
            "lower":lower,"upper":len(best),"greedy_rounds":original,
            "initial_bound":reason,"schedule":best,"queries":queries}
