"""Generate a Coq witness for the leading coefficient of a product of affine residuals."""
import argparse
import json
from pathlib import Path
from .certificate import kernel_artifact
from research.plane_moments import check


def render(r):
    check(r)
    b,h,w,k=[r[z] for z in ("bits","height","width","excluded_count")]
    rows=";\n".join(f"Point ({x}) ({y}) ({z}) ({v})" for x,y,z,v in r["samples"])
    return f"""From Coq Require Import ZArith List Lia.
From LayoutLab Require Import Piecewise PlanePacking PlaneMoments.
Import ListNotations. Open Scope Z_scope.
Definition observations := [{rows}].
Lemma observed : forallb (lies_on {b} 0 {h} {w}) observations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero_moments : low_check observations {k}%nat=true.
Proof. vm_compute. reflexivity. Qed.
Lemma leading : moment observations 0 0 {k} []<>0.
Proof. vm_compute. discriminate. Qed.
Theorem lower_from_interpolation : forall pitch H W fs,
  {h}<=H -> {w}<=W -> pointwise_covers {b} pitch H W fs -> ({k}<length fs)%nat.
Proof.
  intros pitch H W fs HH WW Cover.
  pose proof (restrict_and_change_pitch {b} pitch 0 H W {h} {w} fs HH WW Cover) as Small.
  pose proof (not_k_planes {k} observations {b} 0 {h} {w} _ observed zero_moments leading Small) as L.
  now rewrite length_map in L.
Qed.
Print Assumptions lower_from_interpolation.
"""


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("--replay",action="store_true")
    a=p.parse_args(); r=json.loads(a.spec.read_text())
    kernel_artifact(r,render(r),a.directory,a.replay)
    print("Coq checked the signed integer moment obstruction")
