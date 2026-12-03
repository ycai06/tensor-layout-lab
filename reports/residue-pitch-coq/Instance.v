From Coq Require Import ZArith Lia Ring.
From LayoutLab Require Import Rectangle.
Open Scope Z_scope.
Theorem collision_criterion : forall p0 p1 : Z, ((1) <= p0) -> ((1) <= p1) -> (0 < (2)) -> (0 < p1) -> 
  stored_collision (2) p1 ((p0 * p0) + (1)) (4) (0) <->
  if Z.eqb (Z.gcd ((p0 * p0) + (1)) (4)) 0 then (1 < (2) \/ 1 < p1)
  else Z.abs ((4)/(Z.gcd ((p0 * p0) + (1)) (4))) < (2) /\ Z.abs (((p0 * p0) + (1))/(Z.gcd ((p0 * p0) + (1)) (4))) < p1.
Proof.
  intros. rewrite stored_rectangle. now apply rectangle_gcd_test.
Qed.
Print Assumptions collision_criterion.

Theorem no_collision : forall p0 p1 : Z, ((1) <= p0) -> ((1) <= p1) -> (0 < (2)) -> (0 < p1) -> ~ stored_collision (2) p1 ((p0 * p0) + (1)) (4) (0).
Proof.
  intros. rewrite stored_rectangle. apply short_rows; [lia|].
  intros d Hd [multiple Hmultiple].
  assert (Hstep : d = 1) by lia.
  set (q0 := p0 / 4).
  assert (R0 : p0 = 4*q0+0 \/ p0 = 4*q0+1 \/ p0 = 4*q0+2 \/ p0 = 4*q0+3).
  { unfold q0. pose proof (Z.div_mod p0 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound p0 4 ltac:(lia)). lia. }
  repeat match type of Hstep with _ \/ _ => destruct Hstep as [Hstep|Hstep] end;
  repeat match type of R0 with _ \/ _ => destruct R0 as [R0|R0] end;
  rewrite Hstep, R0 in Hmultiple;
  ring_simplify in Hmultiple; lia.
Qed.
Print Assumptions no_collision.
