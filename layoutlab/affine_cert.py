"""Prove completeness and soundness of a synthesized address family for the generated view."""
import argparse
import json
from pathlib import Path

from .affine_fit import observations
from .certificate import coq_expr,kernel_artifact
from .guardcert import conj,coordinates,pattern,tup
from .guardpair import module,TACTICS
from .integer_fit import check_certificate


def linear(weights,terms):
    products=[f"(({w})*{x})" for w,x in zip(weights,terms,strict=True) if w]
    return "("+"+".join(products or ["0"])+")"


def forall(names,ty="Z"):
    return "forall "+" ".join(names)+" : "+ty+", " if names else ""


def render(spec,result):
    if result["status"] not in ("proved","impossible"):
        raise ValueError("Select a resolved family")
    fs=result["features"]
    coef=[f"c{i}" for i in range(len(fs))]
    cert=result["coordinates"]
    samples=[observations(spec,r,fs) for r in result["samples"]]
    if not check_certificate([a for a,_ in samples],[v for _,v in samples],cert,len(coef)):
        raise ValueError("Invalid integer certificate")
    body,names=module(spec,"layout")
    params=spec.get("parameters",{})
    syms={k:f"p{i}" for i,k in enumerate(params)}
    conditions=[]
    for k,(lo,hi) in params.items():
        conditions.append(f"({lo})<={syms[k]}")
        if hi is not None: conditions.append(f"{syms[k]}<=({hi})")
    for op,a,b in spec.get("where",[]):
        conditions.append(f"{coq_expr(a,syms)} {op} {coq_expr(b,syms)}")
    view=spec["layout"]
    rank=len(view["shape"])+sum((o["op"]=="tile")-(o["op"]=="merge") for o in view.get("ops",[]))
    fields=coordinates("y",rank)
    feature=[f"({coq_expr(f['scale'],syms)}*{fields[f['axis']] if f['axis'] is not None else '(1)'})" for f in fs]
    expr="("+"+".join(f"({a}*{c})" for a,c in zip(feature,coef))+")" if fs else "0"
    args=" ".join(syms.values())
    observe=f"(snd (snd (Layout.observable {args})))"
    box=f"(snd (Layout.domain_box {args}))"
    binder="("+" ".join(coef)+":Z)" if coef else ""
    lines=["From Coq Require Import ZArith Bool Lia Ring.","From LayoutLab Require Import Guarded.","Open Scope Z_scope.",
           body,TACTICS,"Lemma live_address_inj (x y : Z) : Some x = Some y -> x=y. Proof. congruence. Qed.",
           f"Definition agrees {binder} : Prop := {forall(list(syms.values()))}{conj(conditions)} ->"
           f" forall y addr, {box} y -> {observe} y=Some addr -> {expr}=addr."]
    base=[sum(a*b for a,b in zip(row,cert["fixed"])) for row in cert["V"]]
    free=[f"z{i}" for i in range(len(coef)-len(cert["fixed"]))]
    formula=[f"(({a})+{linear(row[len(cert['fixed']):],free)})" for a,row in zip(base,cert["V"])]
    expansion=" ".join(["fst","snd","map_option","bind","axis_backward","untile","split_index","unpad","unslice","both","within",*names])
    if result["status"]=="proved":
        if result["base"]!=base or result["free_directions"]!=[list(col) for col in zip(*(r[len(cert['fixed']):] for r in cert['V']))]:
            raise ValueError("Reported family is inconsistent with the certificate")
        lines.extend([f"Theorem all_members_agree : {forall(free)}agrees {' '.join(formula)}.",
                      "Proof. "+("intros "+" ".join(free)+". " if free else "")+"unfold agrees.",
                      f"  intros {args} Hd {pattern(rank)} addr Hb Hr.",
                      f"  cbv beta iota zeta delta [{expansion}] in Hb,Hr |- *. simplify_guards.",
                      "  repeat match type of Hr with context [if ?b then _ else _] =>"
                      " destruct b eqn:?; cbn beta iota zeta in Hr; try discriminate end.",
                      "  all: try discriminate; simplify_guards; apply live_address_inj in Hr; subst addr;",
                      "    repeat rewrite xor_same by lia; unfold xor_forward; cbn [Z.pow_pos Pos.iter] ;",
                      "    repeat match goal with |- context [2^?n] => let t:=eval vm_compute in (2^n) in progress change (2^n) with t end;",
                      "    repeat match goal with H:?a mod ?b=0 |- _ => progress rewrite H end;",
                      *[f"    try (assert (u{i}=0) by lia; subst u{i});" for i in range(rank)],
                      "    repeat rewrite ?Z.lxor_0_r; reduce_digits; first [ring|nia]. Qed.",
                      "Print Assumptions all_members_agree."])
    agreement=f"agrees {' '.join(coef)}"
    consequent=conj([f"{c}={f}" for c,f in zip(coef,formula)])
    if free: consequent=f"exists {' '.join(free)} : Z, {consequent}"
    theorem="only_these_members" if result["status"]=="proved" else "no_integer_formula"
    if result["status"]=="impossible": consequent="False"
    lines.extend([f"Theorem {theorem} : {forall(coef)}{agreement} -> {consequent}.",
                  "Proof. intros "+" ".join([*coef,"All"])+". unfold agrees in All."])
    for i,(r,(weights,addr)) in enumerate(zip(result["samples"],samples)):
        ps=" ".join(f"({r['parameters'][k]})" for k in params)
        index=tup([f"({j})" for j in r["index"]])
        lines.extend([f"  pose proof (All {ps} ltac:(repeat split; nia) {index} ({addr})"
                      " ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row"+str(i)+".",
                      f"  assert (Linear{i}: {linear(weights,coef)}=({addr}))."
                      f" {{ etransitivity; [|exact Row{i}]; cbv beta iota zeta delta [fst snd]; ring. }}"])
    if result["status"]=="proved" and free:
        values=[linear(row,coef) for row in cert["W"][len(cert["fixed"]):]]
        lines.append("  exists "+", ".join(values)+".")
    lines.append("  repeat split; lia. Qed.")
    lines.append(f"Print Assumptions {theorem}.")
    return "\n\n".join(lines)+"\n"


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("affine_archive",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    a=p.parse_args()
    spec=json.loads((a.affine_archive/"spec.json").read_text())
    r=json.loads((a.affine_archive/"result.json").read_text())
    kernel_artifact(spec,render(spec,r),a.directory,a.replay,{"fit.json":r})
    print("Kernel checked the address family against the guarded reader")
