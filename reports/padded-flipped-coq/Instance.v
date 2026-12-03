From Coq Require Import ZArith List Lia Ring.
From LayoutLab Require Import Dense Strided.
Import ListNotations.
Open Scope Z_scope.

Theorem extents_positive : forall p0 p1 p2 : Z, ((1) <= p0) -> ((0) <= p1) -> ((1) <= p2) -> (0 < p0) /\ (0 < p2) /\ (0 < (1)).
Proof. intros; repeat split; nia. Qed.

Theorem layout_injective : forall p0 p1 p2 x0 x1 x2 y0 y1 y2 : Z,
  ((1) <= p0) ->
  ((0) <= p1) ->
  ((1) <= p2) ->
  (0 <= x0 < p2) ->
  (0 <= x1 < (1)) ->
  (0 <= x2 < p0) ->
  (0 <= y0 < p2) ->
  (0 <= y1 < (1)) ->
  (0 <= y2 < p0) ->
  ((p2 - (1)) + x0 * ((-1)) + x1 * ((0)) + x2 * ((p2 + p1)) = (p2 - (1)) + y0 * ((-1)) + y1 * ((0)) + y2 * ((p2 + p1))) ->
  [x0; x1; x2] = [y0; y1; y2].
Proof.
  intros p0 p1 p2 x0 x1 x2 y0 y1 y2 h0 h1 h2 h3 h4 h5 h6 h7 h8 equality.
  assert (digits_equal : [x2; x0; x1] = [y2; y0; y1]).
  { refine (separated_address_injective [p0; p2; (1)]
       [(p2 + p1); (-1); (0)] _ _ _ (p2 - (1)) _ _ _).
    - repeat (apply separated_cons; [ | first [left; nia | right; cbn [spread];
        repeat first [rewrite Z.abs_eq by nia | rewrite Z.abs_neq by nia]; nia] ]);
        apply separated_nil.
    - repeat (apply Forall2_cons; [assumption | ]); apply Forall2_nil.
    - repeat (apply Forall2_cons; [assumption | ]); apply Forall2_nil.
    - cbn [weighted]. transitivity ((p2 - (1)) + x0 * ((-1)) + x1 * ((0)) + x2 * ((p2 + p1))); [ring | ]. rewrite equality. ring. }
  injection digits_equal; intros; subst; reflexivity.
Qed.

Print Assumptions extents_positive.
Print Assumptions layout_injective.
