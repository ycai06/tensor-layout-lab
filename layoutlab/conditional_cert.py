"""Check a sharp square threshold using a conditional lower bound and a smaller exact cover."""
import argparse
import json
from pathlib import Path
from .certificate import kernel_artifact
from research.conditional_packing import check


def render(r):
    check(r)
    b,h,w,m,t = [r[k] for k in ("bits","height","width","modulus","lower")]
    if h!=w or h<2 or t!=2*(1<<b)-1:
        raise ValueError("Expected a square attaining the analytic upper bound")
    lines=["From Coq Require Import ZArith List Bool Lia.",
           "From LayoutLab Require Import Piecewise PlanePacking ConditionalPacking.",
           "Import ListNotations. Open Scope Z_scope."]
    for i,p in enumerate(r["packs"]):
        rows=";\n".join(f"Obs ({x}) ({y}) ({a}) {k}%nat" for x,y,a,k in p["samples"])
        lines.extend([f"Definition pack{i} := Packing {p['max_plane_weight']}%nat [{rows}].",
                      f"Lemma good{i} : accurate {b} {w} {h} {w} {m} pack{i}=true.",
                      "Proof. vm_compute. reflexivity. Qed."])
    packs=";".join(f"pack{i}" for i in range(len(r["packs"])))
    smaller=r["smaller_square_formulas"]
    if len(smaller)>=t:
        raise ValueError("Smaller square needs a strict upper witness")
    for x in range(h-1):
        for y in range(w-1):
            address=(w-1)*x+(y^(x%(1<<b)))
            if not any(d+u*x+v*y==address for d,u,v in smaller):
                raise ValueError("Smaller square has an uncovered cell")
    formulas=";".join(f"Formula ({d}) ({u}) ({v})" for d,u,v in smaller)
    lines.extend([f"Definition packs := [{packs}].",
        f"Lemma verified : forallb (accurate {b} {w} {h} {w} {m}) packs=true.",
        "Proof. unfold packs. cbn [forallb]. rewrite "+",".join(f"good{i}" for i in range(len(r["packs"])))+". reflexivity. Qed.",
        f"Lemma all_anchors : origin_table {m} {t-2}%nat packs=true. Proof. vm_compute. reflexivity. Qed.",
        f"Theorem large_square_minimum : forall pitch H W fs, {h}<=H -> {w}<=W -> pointwise_covers {b} pitch H W fs -> ({t}<=length fs)%nat.",
        f"Proof. intros. pose proof (restrict_and_change_pitch {b} pitch {w} H W {h} {w} fs H0 H1 H2) as Small.",
        f"  pose proof (condition_on_origin {b} {w} {h} {w} {m} {t-2}%nat packs _ ltac:(lia) ltac:(lia) ltac:(lia) eq_refl verified all_anchors Small) as L.",
        "  now rewrite length_map in L. Qed.",
        f"Definition small_family := [{formulas}].",
        f"Lemma small_checked : grid_ok {b} {w-1} {h-1} {w-1} small_family=true. Proof. vm_compute. reflexivity. Qed.",
        f"Theorem smaller_squares : forall pitch H W, H<={h-1} -> W<={w-1} -> exists fs, (length fs < {t})%nat /\\ pointwise_covers {b} pitch H W fs.",
        f"Proof. intros pitch H W Hh Hw. exists (map (pitch_change {w-1} pitch) small_family).",
        " split; [rewrite length_map; vm_compute; repeat constructor|].",
        f" apply (restrict_and_change_pitch {b} {w-1} pitch {h-1} {w-1} H W small_family Hh Hw).",
        " now apply grid_covers. Qed.",
        "Print Assumptions large_square_minimum.","Print Assumptions smaller_squares."])
    return "\n".join(lines)+"\n"


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    a=p.parse_args()
    r=json.loads(a.spec.read_text())
    kernel_artifact(r,render(r),a.directory,a.replay)
    print("Coq checked both sides of the sharp square threshold")
