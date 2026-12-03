"""Prove capacity bounds and optional tightness directly against the guarded tensor reader."""
import argparse
import json
from pathlib import Path
from .certificate import coq_expr, kernel_artifact
from .guardcert import compile_steps, pattern, tup
from .guardpair import module, TACTICS
from .layout import fields


def render(spec, maximum=None):
    fields(spec, ("check","layout","capacity"), ("parameters","where"))
    if spec["check"] != "in_bounds":
        raise ValueError("Select an allocation capacity check")
    params=spec.get("parameters",{})
    names={n:f"p{i}" for i,n in enumerate(params)}
    args=" ".join(names.values())
    bounds=[]
    for n,(lo,hi) in params.items():
        bounds.append(f"({lo})<={names[n]}")
        if hi is not None:bounds.append(f"{names[n]}<=({hi})")
    bounds.extend(f"{coq_expr(a,names)} {op} {coq_expr(b,names)}" for op,a,b in spec.get("where",[]))
    body,definitions=module(spec,"layout")
    _,shape=compile_steps(spec["layout"],names)
    rank=len(shape)
    box=f"(snd (Layout.domain_box {args}))"
    reader=f"(snd (snd (Layout.observable {args})))"
    cap=coq_expr(spec["capacity"],names)
    decl=f"Variables {args} : Z." if args else ""
    expand="cbv beta iota zeta delta ["+" ".join(["fst","snd","map_option","bind","axis_backward",
            "untile","split_index","unpad","unslice","both","within",*definitions])+"]"
    lines=["From Coq Require Import ZArith Bool Lia Ring.", "From LayoutLab Require Import Guarded.",
           "Open Scope Z_scope.",body,TACTICS,
           "Lemma bounded_some_inj (x y:Z) : Some x=Some y -> x=y. Proof. congruence. Qed.",
           "Section Capacity.",decl,*[f"Hypothesis bound{i} : {cond}." for i,cond in enumerate(bounds)],
           f"Theorem live_bounds : 0<={cap} /\\ forall y addr, {box} y -> {reader} y=Some addr -> 0<=addr<{cap}.",
           "Proof. split.", " - simplify_guards; nia.",
           f" - intros {pattern(rank)} addr Hb Hr. {expand} in Hb,Hr |- *. simplify_guards.",
           "   repeat match type of Hr with context [if ?g then _ else _] => destruct g eqn:?; cbn beta iota zeta in Hr; try discriminate end.",
           "   all: try discriminate; simplify_guards; apply bounded_some_inj in Hr; subst addr; reduce_digits."]
    for i,d in enumerate(shape):
        for p in names.values():
            for term in (f"u{i}",f"({d}-1-u{i})"):
                lines.append(f"   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg {term} {p} ltac:(lia) ltac:(lia)) as H).")
    lines.append("   all: try nia.")
    for i in range(rank):
        lines.append(f"   all: destruct (Z.eq_dec u{i} 0); [subst u{i}|]; try nia.")
    lines.extend(["   all: repeat match goal with H : context [?a mod ?m] |- _ =>"
                  " let r:=eval vm_compute in (a mod m) in lazymatch r with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; progress change (a mod m) with r in H end;",
                  "     lia. Qed."])
    if maximum is not None:
        if not isinstance(maximum,list) or len(maximum)!=rank:
            raise ValueError("Expected one maximum coordinate per output axis")
        y=tup([coq_expr(e,names) for e in maximum])
        lines.extend([f"Theorem capacity_attained : {box} {y} /\\ {reader} {y}=Some ({cap}-1).",
                      f"Proof. {expand}. simplify_guards. split; [repeat split; nia|].",
                      " split_read_guards; simplify_guards; try lia; reduce_digits; f_equal; ring. Qed."])
    lines.extend(["End Capacity.","Print Assumptions live_bounds."])
    if maximum is not None:lines.append("Print Assumptions capacity_attained.")
    return "\n\n".join(lines)+"\n"


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--maximum",type=json.loads)
    p.add_argument("--replay",action="store_true")
    a=p.parse_args();s=json.loads(a.spec.read_text())
    at=a.maximum if not a.replay or a.maximum is not None else json.loads((a.directory/"selection.json").read_text())["maximum"]
    kernel_artifact(s,render(s,at),a.directory,a.replay,{"selection.json":{"maximum":at}})
    print("Coq checked allocation bounds against the guarded reader")
