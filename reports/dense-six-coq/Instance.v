From Coq Require Import ZArith List Lia Ring.
From LayoutLab Require Import Dense.
Import ListNotations.
Open Scope Z_scope.

Theorem extents_positive : forall p0 p1 p2 p3 p4 p5 : Z, ((1) <= p0) -> ((1) <= p1) -> ((1) <= p2) -> ((1) <= p3) -> ((1) <= p4) -> ((1) <= p5) -> (0 < p0) /\ (0 < p1) /\ (0 < p2) /\ (0 < p3) /\ (0 < p4) /\ (0 < p5).
Proof. intros; repeat split; nia. Qed.

Theorem layout_injective : forall p0 p1 p2 p3 p4 p5 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : Z,
  ((1) <= p0) ->
  ((1) <= p1) ->
  ((1) <= p2) ->
  ((1) <= p3) ->
  ((1) <= p4) ->
  ((1) <= p5) ->
  (0 <= x0 < p5) ->
  (0 <= x1 < p4) ->
  (0 <= x2 < p3) ->
  (0 <= x3 < p2) ->
  (0 <= x4 < p1) ->
  (0 <= x5 < p0) ->
  (0 <= y0 < p5) ->
  (0 <= y1 < p4) ->
  (0 <= y2 < p3) ->
  (0 <= y3 < p2) ->
  (0 <= y4 < p1) ->
  (0 <= y5 < p0) ->
  ((0) + x0 * (1) + x1 * (p5) + x2 * (p4 * p5) + x3 * (p3 * p4 * p5) + x4 * (p2 * p3 * p4 * p5) + x5 * (p1 * p2 * p3 * p4 * p5) = (0) + y0 * (1) + y1 * (p5) + y2 * (p4 * p5) + y3 * (p3 * p4 * p5) + y4 * (p2 * p3 * p4 * p5) + y5 * (p1 * p2 * p3 * p4 * p5)) ->
  [x0; x1; x2; x3; x4; x5] = [y0; y1; y2; y3; y4; y5].
Proof.
  intros p0 p1 p2 p3 p4 p5 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 equality.
  assert (digits_equal : [x0; x1; x2; x3; x4; x5] = [y0; y1; y2; y3; y4; y5]).
  { apply (dense_address_injective [p5; p4; p3; p2; p1; p0] _ _ (0)).
    - repeat (apply Forall2_cons; [assumption | ]); apply Forall2_nil.
    - repeat (apply Forall2_cons; [assumption | ]); apply Forall2_nil.
    - cbn [pack]. transitivity ((0) + x0 * (1) + x1 * (p5) + x2 * (p4 * p5) + x3 * (p3 * p4 * p5) + x4 * (p2 * p3 * p4 * p5) + x5 * (p1 * p2 * p3 * p4 * p5)); [ring | ]. rewrite equality. ring. }
  injection digits_equal; intros; subst; reflexivity.
Qed.

Print Assumptions extents_positive.
Print Assumptions layout_injective.
