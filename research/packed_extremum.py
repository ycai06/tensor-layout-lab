"""Check the exact exclusive allocation boundary for the packed K projection."""
import json
from pathlib import Path
import islpy as isl
from layoutlab.certificate import kernel_artifact
from layoutlab.oracle import enumerate_view, replay_refutation
from layoutlab.poly_identity import D,violation_set
from layoutlab.polyhedral import Relations, bounds_obligations, term, variables, verify_polyhedral, view
from layoutlab.polycert import coq_expression, source_address, term as coq_term
from layoutlab.poly_identity import linear_constraint


def attainment(spec,index):
    rel = Relations(spec,2_000_000)
    v = view(rel,spec["layout"])
    names = variables("i",len(index))
    wanted = rel.set(names,[f"{i} = {term(x)}" for i,x in zip(names,index,strict=True)])
    selected = v.forward.intersect_range(wanted)
    if not selected.range().params().is_equal(rel.params): return False
    domain = selected.reverse().wrap().flatten().move_dims(D,0,isl.dim_type.param,0,len(rel.names))
    slack = bounds_obligations(rel,spec,v)[2][2]
    return violation_set(domain,slack) is None


def coq_case(spec,index,root,directory,replay):
    rel = Relations(spec,2_000_000)
    v = view(rel,spec["layout"])
    n = len(rel.names)
    params = ["p_"+p for p in rel.names]
    outputs = variables("o",len(index))
    roots = variables("r",len(root))
    names = [*params,*outputs,*roots]
    def constraints(part,labels):
        return [coq_expression(linear_constraint(c,len(labels)),labels)
                + (" = 0" if c.is_equality() else " >= 0") for c in part.get_constraints()]
    # This case has one polyhedron and needs no existential locals.
    # Refuse a different shape of translation rather than dropping disjuncts.
    pd, = rel.params.from_params().move_dims(D,0,isl.dim_type.param,0,n).get_basic_sets()
    domain, = v.forward.reverse().wrap().flatten().move_dims(D,0,isl.dim_type.param,0,n).get_basic_sets()
    if domain.dim(isl.dim_type.div) or pd.dim(isl.dim_type.div): raise ValueError("case requires a lifted witness")
    premises = " ->\n    ".join(constraints(pd,params))
    clauses = constraints(domain,names) + [f"{source_address(spec['layout'],roots)} = {coq_term(spec['capacity'])} - 1"]
    body = " /\\\n      ".join(clauses)
    src = f"""From Coq Require Import ZArith Lia Ring.
Open Scope Z_scope.
Theorem boundary_is_read : forall {' '.join(params)} : Z,
    {premises} ->
    exists {' '.join(outputs+roots)} : Z,
      {body}.
Proof.
  intros. exists {', '.join(map(coq_term,[*index,*root]))}.
  repeat split; first [solve [lia] | ring].
Qed.
Print Assumptions boundary_is_read.
"""
    kernel_artifact(spec,src,directory,replay,{"coordinate-witness.json":{"output":index,"root":root}})


def audit():
    spec = json.loads(Path("examples/qkv-tight.json").read_text())
    b,t = ["-","B",1],["-","T",1]
    index = [b,3,t,31]
    root = [b,t,1,3,31]
    assert verify_polyhedral(spec)["status"]=="proved" and attainment(spec,index)
    assert not attainment(spec,[b,3,t,30])
    smaller = dict(spec,capacity=["-",spec["capacity"],1])
    wrong = verify_polyhedral(smaller)
    assert wrong["status"]=="refuted" and replay_refutation(smaller,wrong["witness"])
    cells = 0
    for batch in range(1,7):
        for tokens in range(1,10):
            v = enumerate_view(spec["layout"],dict(B=batch,T=tokens))
            maximum = max(value for _,value in v.cells.values())
            assert maximum==batch*tokens*384-129
            assert v.read((batch-1,3,tokens-1,31))==("packed",maximum)
            cells += len(v.cells)
    return spec,index,root,dict(attained_for_all_positive_B_T=True,max_element="384*B*T-129",
        minimum_capacity_in_elements="384*B*T-128",coordinate=index,one_element_short=wrong,
        concrete_shapes=54,concrete_live_reads=cells)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate",type=Path)
    parser.add_argument("--replay",action="store_true")
    a=parser.parse_args()
    spec,index,root,report=audit()
    if a.certificate: coq_case(spec,index,root,a.certificate,a.replay)
    print(json.dumps(report,indent=2))
