"""Synthesize copy-on-write repairs and independently verify their lexicographic cost."""
from itertools import combinations
import z3
from .paged_transition import incompatible,materialize,snapshot,verify_transition


def zsum(xs):
    xs=list(xs)
    if not xs: return z3.IntVal(0)
    return xs[0] if len(xs)==1 else z3.Sum(xs)


class Placement:
    def __init__(self,refs,leased,symmetry):
        # Identifier zero retains the old frame. Positive identifiers select
        # fresh frames, which have identical permissions and capacities.
        n=len(refs)
        colors=min(n,len(leased))
        self.labels=[z3.Int(f"placement_{i}") for i in range(n)]
        constraints=[z3.And(x>=0,x<=colors) for x in self.labels]
        if symmetry:
            previous=z3.IntVal(0)
            for i,x in enumerate(self.labels):
                largest=z3.Int(f"used_prefix_{i}")
                constraints.extend([x<=previous+1,largest==z3.If(x>previous,x,previous)])
                previous=largest
        physical=[z3.If(x==0,-1-ref.source,x) for ref,x in zip(refs,self.labels,strict=True)]
        for i,j in combinations(range(n),2):
            if incompatible(refs[i],refs[j]): constraints.append(physical[i]!=physical[j])
        used=zsum(z3.If(z3.Or(*(x==c for x in self.labels)),1,0) for c in range(1,colors+1))
        # Each elementary lane interval has a fixed set of retained readers.
        # Counting a destination once permits sharing copies of identical data.
        edges=sorted({edge for ref in refs if ref.retained for edge in ref.retained})
        parts=[]
        for lo,hi in zip(edges,edges[1:]):
            readers=[x for ref,x in zip(refs,self.labels,strict=True)
                     if ref.retained and ref.retained[0]<=lo<hi<=ref.retained[1]]
            if not readers: continue
            for c in range(1,colors+1):
                parts.append(z3.If(z3.Or(*(x==c for x in readers)),hi-lo,0))
        self.costs=[used,zsum(parts),zsum(z3.If(x!=0,1,0) for x in self.labels)]
        self.constraints=constraints

    def solver(self,timeout):
        s=z3.Solver();s.set(timeout=timeout);s.add(*self.constraints)
        return s

    def better(self,costs):
        return z3.Or(*(z3.And(*(a==b for a,b in zip(self.costs[:i],costs[:i],strict=True)),
                               self.costs[i]<v) for i,v in enumerate(costs)))

    def read_costs(self,m):
        return [m.eval(p,model_completion=True).as_long() for p in self.costs]


def model_values(problem,m):
    return [m.eval(x,model_completion=True).as_long() for x in problem.labels]


def optimize(spec,params,leased,timeout=3000):
    _,refs=snapshot(spec,params,leased)
    problem=Placement(refs,leased,True)
    solver=problem.solver(timeout)
    state=solver.check()
    if state==z3.unknown: return {"status":"unknown","reason":solver.reason_unknown()}
    if state==z3.unsat:
        unrestricted=Placement(refs,leased,False).solver(timeout)
        verdict=unrestricted.check()
        return {"status":"infeasible" if verdict==z3.unsat else "unknown",
                "optimality_query":unrestricted.to_smt2(),"optimality_outcome":str(verdict)}
    incumbent=solver.model()
    exhausted=False
    for objective in problem.costs:
        lo,hi=0,incumbent.eval(objective,model_completion=True).as_long()
        while lo<hi:
            mid=(lo+hi)//2
            solver.push();solver.add(objective<=mid);state=solver.check()
            if state==z3.sat:
                incumbent=solver.model()
                hi=incumbent.eval(objective,model_completion=True).as_long()
            elif state==z3.unsat: lo=mid+1
            else: exhausted=True
            solver.pop()
            if exhausted: break
        if exhausted: break
        solver.add(objective==hi)
    colors=model_values(problem,incumbent)
    dest=[r.source if color==0 else leased[color-1] for r,color in zip(refs,colors,strict=True)]
    plan=materialize(refs,dest)
    checked=verify_transition(spec,params,leased,plan)
    if checked["status"]!="proved": raise ArithmeticError(("invalid synthesized transition",checked))
    costs=[checked[k] for k in ("fresh_used","copied_token_slots","remapped_references")]
    if costs!=problem.read_costs(incumbent): raise ArithmeticError("objective differs from materialized plan")
    # Recheck the strict lower bound without imposing the color introduction
    # order used while searching. This archived query has no symmetry assumptions.
    final=Placement(refs,leased,False)
    proof=final.solver(timeout)
    proof.add(final.better(costs))
    verdict=proof.check()
    return {"status":"optimal" if verdict==z3.unsat else "feasible","costs":costs,"plan":plan,
            "optimality_query":proof.to_smt2(),"optimality_outcome":str(verdict)}
