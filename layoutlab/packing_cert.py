"""Generate an independently checked finite modular lower bound for a swizzled layout."""
import argparse
import json
from pathlib import Path

from .certificate import kernel_artifact
from research.modular_packing import check


def render(r):
    check(r)
    bits, h, w, m, cap, total, bound = [r[k] for k in
        ("bits", "height", "width", "modulus", "max_plane_weight", "total_weight", "certified_lower")]
    rows = ";\n".join(f"Obs ({x}) ({y}) ({a}) {wt}%nat" for x, y, a, wt in r["samples"])
    return f"""From Coq Require Import ZArith List Bool Lia.
From LayoutLab Require Import Piecewise PlanePacking.
Import ListNotations. Open Scope Z_scope.
Definition samples := [{rows}].
Lemma observed : forallb (valid {bits} {w} {h} {w}) samples=true.
Proof. vm_compute. reflexivity. Qed.
Lemma modular_cap : cap_ok {m} {cap}%nat samples=true.
Proof. vm_compute. reflexivity. Qed.
Lemma measured_total : total samples={total}%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem minimum_from_observations : forall pitch height width fs,
  {h}<=height -> {w}<=width -> pointwise_covers {bits} pitch height width fs ->
  ({bound}<=length fs)%nat.
Proof.
  intros pitch height width fs H W Cover.
  pose proof (restrict_and_change_pitch {bits} pitch {w} height width {h} {w} fs H W Cover) as Small.
  pose proof (packing_lower {m} {cap}%nat samples {bits} {w} {h} {w} _ ltac:(lia) observed modular_cap Small) as L.
  rewrite measured_total,length_map in L.
  destruct (le_dec {bound} (length fs)); [assumption|].
  assert (N:(length fs<={bound-1})%nat) by lia.
  apply (Nat.mul_le_mono_r _ _ {cap}) in N.
  assert (Gap:({bound-1}*{cap}<{total})%nat) by (vm_compute; repeat constructor).
  exfalso. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Gap (Nat.le_trans _ _ _ L N))).
Qed.
Print Assumptions minimum_from_observations.
"""


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec", type=Path)
    p.add_argument("directory", type=Path)
    p.add_argument("--replay", action="store_true")
    a = p.parse_args()
    record = json.loads(a.spec.read_text())
    kernel_artifact(record, render(record), a.directory, a.replay)
    print("Coq checked the weighted modular lower bound")
