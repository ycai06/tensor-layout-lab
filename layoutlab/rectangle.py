"""Exact two-axis alias criterion and constructive witnesses for rectangular strided views."""
import argparse
from itertools import product
import json
from math import gcd
from pathlib import Path

from .certificate import kernel_artifact, coq_expr
from .layout import fields, compile_layout
from .oracle import check_domain, expr
from .verify import Investigation


def parse(spec):
    fields(spec,["check","layout"],["parameters","where"])
    if spec["check"]!="injective": raise ValueError("expected injectivity")
    s=spec["layout"]
    syntax=Investigation(spec.get("parameters",{}),1,spec.get("where",[]))
    compile_layout(s,syntax.env)
    if len(s["shape"])!=2: raise ValueError("expected a two-axis root")
    order=[0,1]
    for op in s.get("ops",[]):
        if op["op"]!="permute": raise ValueError("this criterion requires a complete rectangular view")
        order=[order[i] for i in op["order"]]
    strides=s.get("strides",[s["shape"][1],1])
    return ([s["shape"][i] for i in order],[strides[i] for i in order],s.get("offset",0))


def collision(h,w,a,b):
    if min(h,w)<1: raise ValueError("extents must be positive")
    g=gcd(a,b)
    if g:
        dr,dc=b//g,-a//g
        if abs(dr)>=h or abs(dc)>=w: return None
    else:
        if h==w==1: return None
        dr,dc=(1,0) if h>1 else (0,1)
    return [max(0,dr),max(0,dc)],[max(0,-dr),max(0,-dc)]


def at(spec,params):
    shape,strides,base=parse(spec)
    check_domain(spec,params)
    h,w,a,b,offset=(expr(x,params) for x in [*shape,*strides,base])
    pair=collision(h,w,a,b)
    if pair is None: return {"status":"proved","parameters":params,"gcd":gcd(a,b)}
    def record(x):
        return {"index":x,"read":{"storage":spec["layout"].get("storage","tensor"),
                                 "element":offset+x[0]*a+x[1]*b}}
    return {"status":"refuted","witness":{"parameters":params,"first":record(pair[0]),"second":record(pair[1])}}


def free_names(tree):
    if isinstance(tree,str): return {tree}
    if type(tree) is int: return set()
    return free_names(tree[1])|free_names(tree[2])


def residue_proof(shape,strides,symbols,pre,bindings,offset):
    h,_=shape
    row,col=strides
    if type(h) is not int or type(col) is not int or col==0 or not 1<h<=16: return ""
    modulus=abs(col)
    active=sorted(free_names(row))
    if modulus**len(active)*(h-1)>256: return ""
    for r in product(range(modulus),repeat=len(active)):
        pitch=expr(row,dict(zip(active,r,strict=True)))
        if any((d*pitch)%modulus==0 for d in range(1,h)): return ""
    sh=[coq_expr(x,symbols) for x in shape]
    st=[coq_expr(x,symbols) for x in strides]
    lines=[f"Theorem no_collision : {bindings}{pre}~ stored_collision {sh[0]} {sh[1]} {st[0]} {st[1]} {offset}.",
           "Proof.","  intros. rewrite stored_rectangle. apply short_rows; [lia|].",
           "  intros d Hd [multiple Hmultiple]."]
    def disj(expressions): return " \\/ ".join(expressions)
    lines.append("  assert (Hstep : "+disj([f"d = {d}" for d in range(1,h)])+") by lia.")
    for i,name in enumerate(active):
        x=symbols[name]
        lines.extend([f"  set (q{i} := {x} / {modulus}).",
          f"  assert (R{i} : "+disj([f"{x} = {modulus}*q{i}+{r}" for r in range(modulus)])+").",
          f"  {{ unfold q{i}. pose proof (Z.div_mod {x} {modulus} ltac:(lia)).",
          f"    pose proof (Z.mod_pos_bound {x} {modulus} ltac:(lia)). lia. }}"])
    for label in ["Hstep",*(f"R{i}" for i in range(len(active)))]:
        lines.append(f"  repeat match type of {label} with _ \\/ _ => destruct {label} as [{label}|{label}] end;")
    lines.append("  rewrite Hstep"+ "".join(f", R{i}" for i in range(len(active)))+" in Hmultiple;")
    lines.extend(["  ring_simplify in Hmultiple; lia.","Qed.","Print Assumptions no_collision."])
    return "\n".join(lines)


def certificate(spec,directory,replay=False):
    shape,strides,base=parse(spec)
    params=spec.get("parameters",{})
    symbols={name:f"p{i}" for i,name in enumerate(params)}
    bounds=[]
    for name,(lo,hi) in params.items():
        bounds.append(f"({lo}) <= {symbols[name]}")
        if hi is not None: bounds.append(f"{symbols[name]} <= ({hi})")
    for op,x,y in spec.get("where",[]):
        bounds.append(f"{coq_expr(x,symbols)} {op} {coq_expr(y,symbols)}")
    # The general iff applies to positive extents even if the declared domain
    # also contains malformed instances. Include the premises in the statement.
    dims=[coq_expr(x,symbols) for x in shape]
    a,b=[coq_expr(x,symbols) for x in strides]
    o=coq_expr(base,symbols)
    h,w=dims
    pre="".join(f"({c}) -> " for c in [*bounds,f"0 < {h}",f"0 < {w}"])
    bindings="forall "+" ".join(symbols.values())+" : Z, " if symbols else ""
    common=f"(Z.gcd {a} {b})"
    source=f"""From Coq Require Import ZArith Lia Ring.
From LayoutLab Require Import Rectangle.
Open Scope Z_scope.
Theorem collision_criterion : {bindings}{pre}
  stored_collision {h} {w} {a} {b} {o} <->
  if Z.eqb {common} 0 then (1 < {h} \\/ 1 < {w})
  else Z.abs ({b}/{common}) < {h} /\\ Z.abs ({a}/{common}) < {w}.
Proof.
  intros. rewrite stored_rectangle. now apply rectangle_gcd_test.
Qed.
Print Assumptions collision_criterion.
"""
    special=residue_proof(shape,strides,symbols,pre,bindings,o)
    kernel_artifact(spec,source+"\n"+special+"\n",directory,replay)
    return {"criterion":"gcd of signed strides","unconditional_on_positive_shapes":bool(special)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument("--parameters",help="JSON object for one instance")
    group.add_argument("--certificate",type=Path)
    p.add_argument("--replay",action="store_true")
    opts=p.parse_args()
    spec=json.loads(opts.spec.read_text())
    result=(at(spec,json.loads(opts.parameters)) if opts.parameters is not None
            else certificate(spec,opts.certificate,opts.replay))
    print(json.dumps(result,indent=2))
