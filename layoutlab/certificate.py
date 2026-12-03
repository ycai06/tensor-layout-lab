"""Produce and replay Coq proofs for injectivity of permuted dense and strided layouts.

The statement sums final-index coordinates times *forward-permuted* root
strides. Its proof uses mixed-radix recovery or an inductive separation bound.
No SMT solver call or model is used in this proof.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


class Unsupported(ValueError):
    pass


def coq_expr(value, symbols):
    if type(value) is int:
        return f"({value})"
    if isinstance(value, str) and value in symbols:
        return symbols[value]
    if (isinstance(value,list) and len(value)==3 and isinstance(value[0],str)
            and value[0] in {"+","-","*"}):
        return f"({coq_expr(value[1],symbols)} {value[0]} {coq_expr(value[2],symbols)})"
    raise Unsupported("Expression outside the certificate grammar")


def coq_list(values):
    return "["+"; ".join(values)+"]"


def render(spec):
    # Keep the parser independent of the Z3 compiler. Reject every field and
    # operation we do not model here. External names never enter Coq syntax.
    if (not isinstance(spec,dict) or set(spec)-{"check","parameters","layout"}
            or spec.get("check")!="injective" or "layout" not in spec):
        raise Unsupported("Expected an injectivity query")
    params=spec.get("parameters",{})
    if not isinstance(params,dict): raise Unsupported("Expected parameter object")
    symbols={}
    assumptions=[]
    for i,(name,rng) in enumerate(sorted(params.items())):
        if (not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",name) or not isinstance(rng,list)
                or len(rng)!=2 or type(rng[0]) is not int or
                (rng[1] is not None and (type(rng[1]) is not int or rng[1]<rng[0]))):
            raise Unsupported("Invalid parameter declaration")
        sym=symbols[name]=f"p{i}"
        assumptions.append(f"({rng[0]}) <= {sym}")
        if rng[1] is not None: assumptions.append(f"{sym} <= ({rng[1]})")
    view=spec["layout"]
    if not isinstance(view,dict) or set(view)-{"shape","storage","offset","ops","strides"}:
        raise Unsupported("Unsupported root fields")
    if not isinstance(view.get("storage","tensor"),str) or not view.get("storage","tensor"):
        raise Unsupported("Invalid buffer name")
    if not isinstance(view.get("shape"),list) or not view["shape"]:
        raise Unsupported("Shape must have positive rank")
    dims=[coq_expr(x,symbols) for x in view["shape"]]
    offset=coq_expr(view.get("offset",0),symbols)
    rank=len(dims)
    axes=list(range(rank))
    ops=view.get("ops",[])
    if not isinstance(ops,list):
        raise Unsupported("Expected operations array")
    for op in ops:
        if (not isinstance(op,dict) or set(op)!={"op","order"} or op["op"]!="permute"):
            raise Unsupported("Certificate currently supports permutation chains")
        order=op["order"]
        if (not isinstance(order,list) or any(type(a) is not int for a in order)
                or sorted(order)!=list(range(rank))):
            raise Unsupported("Invalid permutation")
        axes=[axes[j] for j in order]
    axes_inverse=[axes.index(j) for j in reversed(range(rank))]
    shape=[dims[j] for j in axes]
    xs=[f"x{i}" for i in range(rank)]
    ys=[f"y{i}" for i in range(rank)]
    explicit = "strides" in view
    lattice_order = None
    if explicit:
        if not isinstance(view["strides"],list) or len(view["strides"])!=rank:
            raise Unsupported("Expected one stride per root axis")
        strides=[coq_expr(s,symbols) for s in view["strides"]]
        # The sample only proposes an axis order. Coq must prove separation
        # for the entire parameter domain before it can certify a layout.
        from .oracle import expr
        sample={name:interval[0] for name,interval in params.items()}
        order=sorted(range(rank),key=lambda axis:abs(expr(view["strides"][axis],sample)),reverse=True)
        if all(type(x) is int for x in [*view["shape"], *view["strides"]]) and min(view["shape"]) > 0:
            from .lattice import elimination_order
            if elimination_order(view["shape"], view["strides"], "interval") is None:
                lattice_order = elimination_order(view["shape"], view["strides"])
                if lattice_order is not None:
                    order = lattice_order
        axes_inverse=[axes.index(j) for j in order]
    else:
        strides=[" * ".join(dims[axis+1:]) or "1" for axis in range(rank)]
    def address(coords):
        terms=[f"{idx} * ({strides[axis]})" for idx,axis in zip(coords,axes)]
        return offset+" + "+" + ".join(terms)
    def digits(coords): return coq_list([coords[i] for i in axes_inverse])

    # Prove positive extents separately; an empty logical box could otherwise
    # turn a malformed instance into a vacuously valid injectivity theorem.
    param_binder=("forall "+" ".join(symbols.values())+" : Z, ") if symbols else ""
    pre="".join(f"({a}) -> " for a in assumptions)
    wf=param_binder+pre+" /\\ ".join(f"(0 < {d})" for d in dims)
    bounds=[f"0 <= {v} < {s}" for vs in (xs,ys) for v,s in zip(vs,shape)]
    variables=" ".join([*symbols.values(),*xs,*ys])
    hypotheses=" ".join(f"h{i}" for i in range(len(bounds)+len(assumptions)))
    proposition="\n  ".join(f"({x}) ->" for x in [*assumptions,*bounds,address(xs)+" = "+address(ys)])
    if lattice_order is not None:
        from math import gcd
        steps = []
        for position, axis in enumerate(order):
            tail = order[position + 1:]
            span = sum((view["shape"][i]-1)*abs(view["strides"][i]) for i in tail)
            spacing = gcd(*(view["strides"][i] for i in tail))
            stride = strides[axis]
            steps.append(f"""apply distinguishable_cons; [ | change (forall j k : Z,
          -{dims[axis]} < j < {dims[axis]} -> -{span} <= j*{stride} <= {span} ->
          j*{stride} = k*{spacing} -> j=0); intros; lia ].""")
        proof_prelude = f"""refine (lattice_address_injective {coq_list([dims[j] for j in order])}
       {coq_list([strides[j] for j in order])} _ _ _ {offset} _ _ _).
    - """ + "\n      ".join(steps) + " apply distinguishable_nil."
        libraries="Dense Strided Lattice"
        formula="weighted"
    elif explicit:
        proof_prelude = f"""refine (separated_address_injective {coq_list([dims[j] for j in order])}
       {coq_list([strides[j] for j in order])} _ _ _ {offset} _ _ _).
    - repeat (apply separated_cons; [ | first [left; nia | right; cbn [spread];
        repeat first [rewrite Z.abs_eq by nia | rewrite Z.abs_neq by nia]; nia] ]);
        apply separated_nil."""
        libraries="Dense Strided"
        formula="weighted"
    else:
        proof_prelude=f"apply (dense_address_injective {coq_list(list(reversed(dims)))} _ _ {offset})."
        libraries="Dense"
        formula="pack"
    return f"""From Coq Require Import ZArith List Lia Ring.
From LayoutLab Require Import {libraries}.
Import ListNotations.
Open Scope Z_scope.

Theorem extents_positive : {wf}.
Proof. intros; repeat split; nia. Qed.

Theorem layout_injective : forall {variables} : Z,
  {proposition}
  {coq_list(xs)} = {coq_list(ys)}.
Proof.
  intros {variables} {hypotheses} equality.
  assert (digits_equal : {digits(xs)} = {digits(ys)}).
  {{ {proof_prelude}
    - repeat (apply Forall2_cons; [assumption | ]); apply Forall2_nil.
    - repeat (apply Forall2_cons; [assumption | ]); apply Forall2_nil.
    - cbn [{formula}]. transitivity ({address(xs)}); [ring | ]. rewrite equality. ring. }}
  injection digits_equal; intros; subst; reflexivity.
Qed.

Print Assumptions extents_positive.
Print Assumptions layout_injective.
"""


def proof_libraries(source):
    if "Import Piecewise PlanePacking ConditionalPacking." in source:
        return ["Guarded.v", "Piecewise.v", "PlanePacking.v", "ConditionalPacking.v"]
    if "Import Piecewise PlanePacking PlaneMoments." in source:
        return ["Guarded.v", "Piecewise.v", "PlanePacking.v", "PlaneMoments.v"]
    if "Import Piecewise PlanePacking." in source:
        return ["Guarded.v", "Piecewise.v", "PlanePacking.v"]
    if "Import Reshape." in source:
        return ["Reshape.v"]
    if "Import Dense Guarded." in source:
        return ["Dense.v","Guarded.v"]
    if "Import PtxTrace." in source:
        return ["Guarded.v","PtxTrace.v"]
    if "Import Guarded." in source:
        return ["Guarded.v"]
    if "Import Rectangle." in source:
        return ["Rectangle.v"]
    if "Import BitLinear Routes." in source:
        return ["BitLinear.v","Routes.v"]
    if "Import BitLinear." in source:
        return ["BitLinear.v"]
    if "Import Dense Strided Lattice." in source:
        return ["Dense.v", "Strided.v", "Lattice.v"]
    if "Import Dense Strided." in source:
        return ["Dense.v", "Strided.v"]
    return ["Dense.v"] if "Import Dense." in source else []


def kernel_check(source,directory):
    d=directory
    (d/"Instance.v").write_text(source)
    libraries = proof_libraries(source)
    for lib in libraries:
        shutil.copyfile(ROOT/"proofs"/lib,d/lib)
    commands=[["coqc","-Q",".","LayoutLab",f] for f in [*libraries,"Instance.v"]]
    commands.append(["coqchk","-silent","-Q",".","LayoutLab","LayoutLab.Instance"])
    logs=[]
    for cmd in commands:
        proc=subprocess.run([str(ROOT/"scripts/coq"),*cmd],cwd=d,capture_output=True,text=True,timeout=60)
        logs.append("$ "+" ".join(cmd)+"\n"+proc.stdout+proc.stderr)
        if proc.returncode or "Axioms:" in proc.stdout:
            raise RuntimeError("\n".join(logs))
    return "\n".join(logs)


def kernel_artifact(spec,source,directory,replaying=False,records=None):
    records={"spec.json":spec,**(records or {})}
    libs=proof_libraries(source)
    if replaying:
        for name,obj in records.items():
            if json.loads((directory/name).read_text())!=obj:
                raise ValueError(f"Archived {name} differs from the regenerated certificate")
        for lib in libs:
            if (directory/lib).read_bytes()!=(ROOT/"proofs"/lib).read_bytes():
                raise ValueError(f"Certificate differs from current library {lib}")
        if (directory/"Instance.v").read_text()!=source:
            raise ValueError("Certificate differs from regenerated source")
    elif directory.exists():
        raise ValueError("Choose a new evidence directory")
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        log=kernel_check(source,work)
        if not replaying:
            directory.mkdir(parents=True)
            try:
                for name in [*libs,"Instance.v"]:
                    shutil.copyfile(work/name,directory/name)
                for name,obj in records.items():
                    (directory/name).write_text(json.dumps(obj,indent=2)+"\n")
                (directory/"check.log").write_text(log)
            except BaseException:
                shutil.rmtree(directory)
                raise


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    a=p.parse_args()
    try:
        spec=json.loads(a.spec.read_text())
        source=render(spec)
        kernel_artifact(spec,source,a.directory,a.replay)
        print("Kernel checked: positive extents and injectivity for this layout")
        return 0
    except (ValueError,OSError,RuntimeError,subprocess.TimeoutExpired) as exc:
        print(str(exc),file=sys.stderr)
        return 2

if __name__=="__main__":
    raise SystemExit(main())
