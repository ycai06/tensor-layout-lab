"""Kernel-check source/target reshape feasibility or an exact impossible instance."""
import argparse
import json
from pathlib import Path

from .certificate import coq_expr, kernel_artifact
from .oracle import check_domain
from .reshape import concrete,coefficients,periods,schema,synthesize,verify_reshape


def seq(values): return "["+";".join(values)+"]"


def render(spec,point=None):
    schema(spec)
    # Use the shared parser for expression validation and domain feasibility.
    outcome=verify_reshape(spec)
    if outcome.status=="invalid":
        raise ValueError("Invalid reshape specification")
    if outcome.status=="refuted" and point is None:
        point=outcome.witness["parameters"]
    params=spec.get("parameters",{})
    syms={k:f"p{i}" for i,k in enumerate(params)}
    source=spec["source"]
    shape=[coq_expr(d,syms) for d in source["shape"]]
    if "strides" in source:
        strides=[coq_expr(s,syms) for s in source["strides"]]
    else:
        strides=["(1)" for _ in shape]
        for j in reversed(range(len(shape)-1)):
            strides[j]=f"({strides[j+1]}*{shape[j+1]})"
    dst=[coq_expr(d,syms) for d in spec["target_shape"]]
    axes=[f"({d},{s})" for d,s in zip(shape,strides,strict=True)]
    if spec.get("order","C")=="C":
        dst.reverse()
        axes.reverse()
    constraints=[]
    for k,(lo,hi) in params.items():
        constraints.append(f"({lo})<={syms[k]}")
        if hi is not None: constraints.append(f"{syms[k]}<=({hi})")
    for op,a,b in spec.get("where",[]):
        constraints.append(f"{coq_expr(a,syms)} {op} {coq_expr(b,syms)}")
    lines=["From Coq Require Import ZArith Bool List Lia Ring.","From LayoutLab Require Import Reshape.",
           "Import ListNotations.","Open Scope Z_scope.","Section Layout."]
    if point is None:
        if syms: lines.append(f"Variables {' '.join(syms.values())} : Z.")
        lines.extend(f"Hypothesis H{i}: {t}." for i,t in enumerate(constraints))
    else:
        check_domain(spec,point)
        lines.extend(f"Definition {v}:Z:=({point[k]})." for k,v in syms.items())
        if constraints:
            lines.extend(["Lemma inside_domain : "+" /\\ ".join(constraints)+".",
                          "Proof. unfold "+",".join(syms.values())+"; repeat split; nia. Qed." if syms
                          else "Proof. repeat split; nia. Qed."])
    lines.extend([f"Definition src:list axis:={seq(axes)}.",f"Definition dst:list Z:={seq(dst)}.",
                  "Definition feasible := exists target, map fst target=dst /\\ "
                  "forall i, 0<=i<volume dst -> flat src i=flat target i."])
    positive=point is None or synthesize(spec,point)["status"]=="proved"
    if positive:
        lines.extend([
          "Theorem always_feasible : feasible.",
          "Proof. unfold feasible. assert (Size:volume (map fst src)=volume dst) by "
          "(cbv beta iota zeta delta [volume src dst map fst]; first [ring|nia]).",
          "  destruct (Z.eq_dec (volume dst) 0) as [Empty|Nonempty]; [apply empty_has_view; exact Empty|].",
          "  assert (Hp:positive src) by (unfold positive,src; repeat constructor; cbn [fst]; "
          "cbv beta iota zeta delta [volume dst] in Nonempty; nia).",
          "  assert (Hd:pos_dims dst) by (unfold pos_dims,dst; repeat constructor; "
          "cbv beta iota zeta delta [volume dst] in Nonempty; nia).",
          "  apply (proj2 (reshape_iff src dst Hp Hd Size)). intros q Hq Hco.",
          "  cbv beta iota zeta delta [volume dst] in Hq,Nonempty.",
          "  cbv beta iota zeta delta [raw src coefficient impulse] in Hco.",
          "  cbv beta iota zeta delta [periods dst In].",
          "  repeat match goal with |- context [(?x =? ?y)] => destruct (Z.eqb_spec x y); cbn [In]; try nia end.",
          "  all: repeat match type of Hco with context [(?x =? ?y)] => destruct (Z.eqb_spec x y); try nia end.",
          "  all: intuition nia. Qed.", "End Layout.","Print Assumptions always_feasible."])
    else:
        old,new,strides,_,order=concrete(spec,point)
        from math import prod
        if prod(old)!=prod(new):
            # Equal element count is a distinct requirement. An empty target's
            # pointwise condition alone would otherwise hold vacuously.
            lines.extend(["Theorem incompatible_volume : volume (map fst src)<>volume dst.",
                          "Proof. vm_compute; discriminate. Qed.","End Layout.","Print Assumptions incompatible_volume."])
        else:
            possible={k for d,k in zip(new,periods(new,order),strict=True) if d>1}
            missing=min(k for k in coefficients(old,strides,order) if k not in possible)
            lines.extend(["Theorem impossible_instance : ~feasible.","Proof. intro E.",
                   "  assert (Hp:positive src) by (unfold src,positive; repeat constructor; vm_compute; discriminate).",
                   "  assert (Hd:pos_dims dst) by (unfold dst,pos_dims; repeat constructor; vm_compute; discriminate).",
                   "  assert (Sz:volume (map fst src)=volume dst) by reflexivity.",
                   f"  pose proof (proj1 (reshape_iff src dst Hp Hd Sz) E {missing}) as P.",
                   f"  assert (R:1<={missing}<volume dst) by (split; vm_compute; discriminate || reflexivity).",
                   f"  assert (C:coefficient (raw 1 src) {missing}<>0) by (vm_compute; discriminate).",
                   "  specialize (P R C). vm_compute in P. intuition discriminate. Qed.",
                   "End Layout.","Print Assumptions impossible_instance."])
    return "\n".join(lines)+"\n",point


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--at",type=json.loads)
    p.add_argument("--replay",action="store_true")
    a=p.parse_args()
    spec=json.loads(a.spec.read_text())
    at=a.at
    if a.replay and at is None: at=json.loads((a.directory/"selection.json").read_text())["point"]
    proof,point=render(spec,at)
    kernel_artifact(spec,proof,a.directory,a.replay,{"selection.json":{"point":point}})
    print("Coq checked reshape feasibility statement")
