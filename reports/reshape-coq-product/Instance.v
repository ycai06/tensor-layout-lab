From Coq Require Import ZArith Bool List Lia Ring.
From LayoutLab Require Import Reshape.
Import ListNotations.
Open Scope Z_scope.
Section Layout.
Variables p0 p1 p2 : Z.
Hypothesis H0: (1)<=p0.
Hypothesis H1: (1)<=p1.
Hypothesis H2: (1)<=p2.
Hypothesis H3: p2 = (p0 * p1).
Definition src:list axis:=[((2),(-1));(p1,(-2));(p0,((p1 * (2)) * (-1)))].
Definition dst:list Z:=[(2);p2].
Definition feasible := exists target, map fst target=dst /\ forall i, 0<=i<volume dst -> flat src i=flat target i.
Theorem always_feasible : feasible.
Proof. unfold feasible. assert (Size:volume (map fst src)=volume dst) by (cbv beta iota zeta delta [volume src dst map fst]; first [ring|nia]).
  destruct (Z.eq_dec (volume dst) 0) as [Empty|Nonempty]; [apply empty_has_view; exact Empty|].
  assert (Hp:positive src) by (unfold positive,src; repeat constructor; cbn [fst]; cbv beta iota zeta delta [volume dst] in Nonempty; nia).
  assert (Hd:pos_dims dst) by (unfold pos_dims,dst; repeat constructor; cbv beta iota zeta delta [volume dst] in Nonempty; nia).
  apply (proj2 (reshape_iff src dst Hp Hd Size)). intros q Hq Hco.
  cbv beta iota zeta delta [volume dst] in Hq,Nonempty.
  cbv beta iota zeta delta [raw src coefficient impulse] in Hco.
  cbv beta iota zeta delta [periods dst In].
  repeat match goal with |- context [(?x =? ?y)] => destruct (Z.eqb_spec x y); cbn [In]; try nia end.
  all: repeat match type of Hco with context [(?x =? ?y)] => destruct (Z.eqb_spec x y); try nia end.
  all: intuition nia. Qed.
End Layout.
Print Assumptions always_feasible.
