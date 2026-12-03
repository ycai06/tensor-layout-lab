From Coq Require Import ZArith List Lia Ring.
From LayoutLab Require Import Dense Strided Lattice.
Import ListNotations.
Open Scope Z_scope.

Theorem extents_positive : (0 < (2)) /\ (0 < (2)) /\ (0 < (2)).
Proof. intros; repeat split; nia. Qed.

Theorem layout_injective : forall x0 x1 x2 y0 y1 y2 : Z,
  (0 <= x0 < (2)) ->
  (0 <= x1 < (2)) ->
  (0 <= x2 < (2)) ->
  (0 <= y0 < (2)) ->
  (0 <= y1 < (2)) ->
  (0 <= y2 < (2)) ->
  ((0) + x0 * ((2)) + x1 * ((3)) + x2 * ((4)) = (0) + y0 * ((2)) + y1 * ((3)) + y2 * ((4))) ->
  [x0; x1; x2] = [y0; y1; y2].
Proof.
  intros x0 x1 x2 y0 y1 y2 h0 h1 h2 h3 h4 h5 equality.
  assert (digits_equal : [x1; x0; x2] = [y1; y0; y2]).
  { refine (lattice_address_injective [(2); (2); (2)]
       [(3); (2); (4)] _ _ _ (0) _ _ _).
    - apply distinguishable_cons; [ | change (forall j k : Z,
          -(2) < j < (2) -> -6 <= j*(3) <= 6 ->
          j*(3) = k*2 -> j=0); intros; lia ].
      apply distinguishable_cons; [ | change (forall j k : Z,
          -(2) < j < (2) -> -4 <= j*(2) <= 4 ->
          j*(2) = k*4 -> j=0); intros; lia ].
      apply distinguishable_cons; [ | change (forall j k : Z,
          -(2) < j < (2) -> -0 <= j*(4) <= 0 ->
          j*(4) = k*0 -> j=0); intros; lia ]. apply distinguishable_nil.
    - repeat (apply Forall2_cons; [assumption | ]); apply Forall2_nil.
    - repeat (apply Forall2_cons; [assumption | ]); apply Forall2_nil.
    - cbn [weighted]. transitivity ((0) + x0 * ((2)) + x1 * ((3)) + x2 * ((4))); [ring | ]. rewrite equality. ring. }
  injection digits_equal; intros; subst; reflexivity.
Qed.

Print Assumptions extents_positive.
Print Assumptions layout_injective.
