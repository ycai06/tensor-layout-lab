"""Generate Coq proofs that two JSON views have equal shapes, masks and tagged addresses."""
import argparse
import json
from pathlib import Path
import re

from .certificate import coq_expr, kernel_artifact
from .guardcert import compile_steps, pattern, render


TACTICS = r"""
Ltac simplify_guards :=
  repeat match goal with
  | H: andb _ _ = true |- _ => apply andb_true_iff in H; destruct H
  | H: (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H: (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H: (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H: (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H: (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H: _ /\ _ |- _ => destruct H
  end.
Ltac split_read_guards :=
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b eqn:?; cbn beta iota zeta
  end.
Ltac reduce_digits :=
  repeat first [progress rewrite Z.div_small by lia |
                progress rewrite Z.mod_small by lia |
                progress rewrite xor_same by lia |
                progress rewrite xor_involution].
"""


def module(spec, side):
    name = side.title()
    # Imports stay at file scope. Each side retains its own stage theorems.
    source = render(spec, side, export=True)
    lines = [s for s in source.splitlines() if not s.startswith(("From ", "Open Scope", "Print Assumptions"))]
    body = "\n".join(lines)
    definitions = [f"{name}.{v}" for v in re.findall(r"^Definition (\w+)", body, re.M)]
    return f"Module {name}.\n{body}\nEnd {name}.", definitions


def render_pair(spec):
    if spec.get("check") != "equivalent":
        raise ValueError("Select an equivalence problem")
    params = spec.get("parameters", {})
    symbols = {k:f"p{i}" for i,k in enumerate(params)}
    bounds = []
    for name, (lo, hi) in params.items():
        bounds.append(f"({lo}) <= {symbols[name]}")
        if hi is not None:
            bounds.append(f"{symbols[name]} <= ({hi})")
    for op, x, y in spec.get("where", []):
        bounds.append(f"{coq_expr(x,symbols)} {op} {coq_expr(y,symbols)}")
    ranks = [len(compile_steps(spec[k],symbols)[1]) for k in ("left","right")]
    if ranks[0] != ranks[1]:
        raise ValueError("View output ranks differ")
    prefix = ["From Coq Require Import ZArith Bool Lia Ring.", "From LayoutLab Require Import Guarded.",
              "Open Scope Z_scope."]
    definitions = []
    for side in ("left", "right"):
        body, names = module(spec, side)
        prefix.append(body)
        definitions.extend(names)
    prefix.extend([TACTICS, "Section Pair."])
    args = " ".join(symbols.values())
    if args:
        prefix.append(f"Variables {args} : Z.")
    prefix.extend(f"Hypothesis bound{i} : {v}." for i,v in enumerate(bounds))
    def exposed(side, function):
        return f"({side.title()}.{function} {args})"

    tags = {spec[s].get("storage","tensor"): i for i,s in enumerate(("left","right"))}
    for side in ("left","right"):
        observ = exposed(side,"observable")
        tag = tags[spec[side].get("storage","tensor")]
        prefix.append(f"Definition {side}_shape := fst (snd {observ}).")
        prefix.append(f"Definition {side}_read y := map_option (fun z:Z => (({tag}):Z,z)) (snd (snd {observ}) y).")
    expand = " ".join(["fst","snd","map_option","bind","axis_backward","untile","split_index","unpad","unslice",
                       "both","within","left_shape","right_shape","left_read","right_read", *definitions])
    normalize = f"cbv beta iota zeta delta [{expand}]"
    prefix.extend([
        "Theorem equal_shapes : left_shape = right_shape.",
        f"Proof. {normalize}; repeat f_equal; try ring; try lia. Qed.",
        f"Theorem equal_boxes : forall y, snd {exposed('left','domain_box')} y <-> snd {exposed('right','domain_box')} y.",
        f"Proof. intros {pattern(ranks[0])}. {normalize}; first [tauto | intuition nia]. Qed.",
        f"Theorem equal_observations : forall y, snd {exposed('left','domain_box')} y -> left_read y = right_read y.",
        f"Proof. intros {pattern(ranks[0])} Hy. {normalize} in Hy |- *. simplify_guards.",
        "  split_read_guards; simplify_guards; try reflexivity; try lia;",
        "  reduce_digits; try reflexivity; try lia; repeat first [solve [reflexivity | ring | nia] | progress f_equal]. Qed.",
        "End Pair.", "Print Assumptions equal_shapes.", "Print Assumptions equal_boxes.", "Print Assumptions equal_observations.",
    ])
    return "\n\n".join(prefix)+"\n"


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay", action="store_true")
    a=p.parse_args()
    spec=json.loads(a.spec.read_text())
    kernel_artifact(spec,render_pair(spec),a.directory,a.replay)
    print("Coq checked equal output extents and every in-box tagged read")
