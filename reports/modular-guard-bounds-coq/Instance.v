From Coq Require Import ZArith Lia Nsatz.

Open Scope Z_scope.

Theorem capacity_0 : forall p_N p_W : Z, 
    (((-1)) + ((1) * p_N)) >= 0 ->
    (((-1)) + ((1) * p_W)) >= 0 ->
    ((p_N * p_W) + ((2) * p_W)) >= 0.
Proof.
  intros.
  assert (Hidentity : 1 * ((p_N * p_W) + ((2) * p_W)) = ((3) + (1 * (((-1)) + ((1) * p_N))) + (3 * (((-1)) + ((1) * p_W))) + (1 * (((-1)) + ((1) * p_N)) * (((-1)) + ((1) * p_W))))) by ring.
  assert (Hp0 : 0 <= (3)) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp1 : 0 <= (1 * (((-1)) + ((1) * p_N)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp2 : 0 <= (3 * (((-1)) + ((1) * p_W)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp3 : 0 <= (1 * (((-1)) + ((1) * p_N)) * (((-1)) + ((1) * p_W)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hsum : 0 <= 1 * ((p_N * p_W) + ((2) * p_W))) by (rewrite Hidentity; lia).
  lia.
Qed.
Print Assumptions capacity_0.

Theorem lower_bound_0_zero : forall p_N p_W out0 out1 root0 root1 local0 local1 : Z, 
    (((2)) + ((-1) * out0) + ((3) * local1)) = 0 ->
    (((1)) + ((1) * local0)) = 0 ->
    (((-1) * out0) + ((1) * root1)) = 0 ->
    (((1) * root0)) = 0 ->
    (((1) * out1)) = 0 ->
    (((-1)) + ((1) * p_W)) >= 0 ->
    (((-1)) + ((1) * p_N)) >= 0 ->
    (((1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_W) + ((-1) * out0)) >= 0 ->
    ((-1) + ((root0 * p_W) + (root1 * (2)))) >= 0.
Proof.
  intros.
  assert (Hidentity : 1 * ((-1) + ((root0 * p_W) + (root1 * (2)))) = ((1 * (((-1)) + ((2) * out0))))).
  {
    assert (Hring : 1 * (1 * ((-1) + ((root0 * p_W) + (root1 * (2)))) - ((1 * (((-1)) + ((2) * out0))))) = (((((2))) * (((-1) * out0) + ((1) * root1))) + ((((1) * p_W)) * (((1) * root0))))) by ring.
    assert (E0 : (((-1) * out0) + ((1) * root1)) = 0) by lia.
    assert (E1 : (((1) * root0)) = 0) by lia.
    assert (Hz : (((((2))) * (((-1) * out0) + ((1) * root1))) + ((((1) * p_W)) * (((1) * root0)))) = 0) by (rewrite E0, E1; ring).
    rewrite Hz in Hring. apply Z.mul_eq_0 in Hring.
    destruct Hring as [Hbad | Hzero]; [discriminate | now apply Z.sub_move_0_r].
  }
  assert (Hp0 : 0 <= (1 * (((-1)) + ((2) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hsum : 0 <= 1 * ((-1) + ((root0 * p_W) + (root1 * (2))))) by (rewrite Hidentity; lia).
  lia.
Qed.
Print Assumptions lower_bound_0_zero.

Theorem lower_bound_0_positive : forall p_N p_W out0 out1 root0 root1 local0 local1 : Z, 
    (((-1) * out0) + ((1) * root1)) = 0 ->
    (((-1) * out1) + ((1) * root0)) = 0 ->
    (((-1)) + ((1) * out1)) >= 0 ->
    (((-1)) + ((1) * p_N) + ((-1) * out1)) >= 0 ->
    (((1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_W) + ((-1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_N)) >= 0 ->
    (((-1)) + ((1) * p_W)) >= 0 ->
    (((-1)) + ((1) * out1) + ((-3) * local0)) >= 0 ->
    (((2)) + ((-1) * out0) + ((3) * local1)) >= 0 ->
    (((1)) + ((1) * out0) + ((-1) * out1) + ((3) * local0) + ((-3) * local1)) >= 0 ->
    ((-1) + ((root0 * p_W) + (root1 * (2)))) >= 0.
Proof.
  intros.
  assert (Hidentity : 1 * ((-1) + ((root0 * p_W) + (root1 * (2)))) = ((1 * (((-1)) + ((1) * out1))) + (3 * (((1) * out0))) + (1 * (((-1)) + ((1) * p_W) + ((-1) * out0))) + (1 * (((-1)) + ((1) * out1)) * (((1) * out0))) + (1 * (((-1)) + ((1) * out1)) * (((-1)) + ((1) * p_W) + ((-1) * out0))))).
  {
    assert (Hring : 1 * (1 * ((-1) + ((root0 * p_W) + (root1 * (2)))) - ((1 * (((-1)) + ((1) * out1))) + (3 * (((1) * out0))) + (1 * (((-1)) + ((1) * p_W) + ((-1) * out0))) + (1 * (((-1)) + ((1) * out1)) * (((1) * out0))) + (1 * (((-1)) + ((1) * out1)) * (((-1)) + ((1) * p_W) + ((-1) * out0))))) = (((((2))) * (((-1) * out0) + ((1) * root1))) + ((((1) * p_W)) * (((-1) * out1) + ((1) * root0))))) by ring.
    assert (E0 : (((-1) * out0) + ((1) * root1)) = 0) by lia.
    assert (E1 : (((-1) * out1) + ((1) * root0)) = 0) by lia.
    assert (Hz : (((((2))) * (((-1) * out0) + ((1) * root1))) + ((((1) * p_W)) * (((-1) * out1) + ((1) * root0)))) = 0) by (rewrite E0, E1; ring).
    rewrite Hz in Hring. apply Z.mul_eq_0 in Hring.
    destruct Hring as [Hbad | Hzero]; [discriminate | now apply Z.sub_move_0_r].
  }
  assert (Hp0 : 0 <= (1 * (((-1)) + ((1) * out1)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp1 : 0 <= (3 * (((1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp2 : 0 <= (1 * (((-1)) + ((1) * p_W) + ((-1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp3 : 0 <= (1 * (((-1)) + ((1) * out1)) * (((1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp4 : 0 <= (1 * (((-1)) + ((1) * out1)) * (((-1)) + ((1) * p_W) + ((-1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hsum : 0 <= 1 * ((-1) + ((root0 * p_W) + (root1 * (2))))) by (rewrite Hidentity; lia).
  lia.
Qed.
Print Assumptions lower_bound_0_positive.

Theorem lower_bound_0 : forall p_N p_W out0 out1 root0 root1 local0 local1 : Z, (((-1) * out0) + ((1) * root1)) = 0 ->
    (((-1) * out1) + ((1) * root0)) = 0 ->
    (((1) * out1)) >= 0 ->
    (((-1)) + ((1) * p_N) + ((-1) * out1)) >= 0 ->
    (((1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_W) + ((-1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_N)) >= 0 ->
    (((-1)) + ((1) * p_W)) >= 0 ->
    (((-1)) + ((1) * out1) + ((-3) * local0)) >= 0 ->
    (((2)) + ((-1) * out0) + ((3) * local1)) >= 0 ->
    (((1)) + ((1) * out0) + ((-1) * out1) + ((3) * local0) + ((-3) * local1)) >= 0 ->
    ((-1) + ((root0 * p_W) + (root1 * (2)))) >= 0.
Proof. intros.
  destruct (Z.eq_dec ((((1) * out1))) 0).
  - apply (lower_bound_0_zero p_N p_W out0 out1 root0 root1 local0 local1); lia.
  - apply (lower_bound_0_positive p_N p_W out0 out1 root0 root1 local0 local1); lia.
Qed.
Print Assumptions lower_bound_0.

Theorem upper_bound_0 : forall p_N p_W out0 out1 root0 root1 local0 local1 : Z, 
    (((-1) * out0) + ((1) * root1)) = 0 ->
    (((-1) * out1) + ((1) * root0)) = 0 ->
    (((1) * out1)) >= 0 ->
    (((-1)) + ((1) * p_N) + ((-1) * out1)) >= 0 ->
    (((1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_W) + ((-1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_N)) >= 0 ->
    (((-1)) + ((1) * p_W)) >= 0 ->
    (((-1)) + ((1) * out1) + ((-3) * local0)) >= 0 ->
    (((2)) + ((-1) * out0) + ((3) * local1)) >= 0 ->
    (((1)) + ((1) * out0) + ((-1) * out1) + ((3) * local0) + ((-3) * local1)) >= 0 ->
    ((((p_N * p_W) + ((2) * p_W)) - 1) - ((-1) + ((root0 * p_W) + (root1 * (2))))) >= 0.
Proof.
  intros.
  assert (Hidentity : 1 * ((((p_N * p_W) + ((2) * p_W)) - 1) - ((-1) + ((root0 * p_W) + (root1 * (2))))) = ((3) + (1 * (((-1)) + ((1) * p_N) + ((-1) * out1))) + (1 * (((1) * out0))) + (3 * (((-1)) + ((1) * p_W) + ((-1) * out0))) + (1 * (((-1)) + ((1) * p_N) + ((-1) * out1)) * (((1) * out0))) + (1 * (((-1)) + ((1) * p_N) + ((-1) * out1)) * (((-1)) + ((1) * p_W) + ((-1) * out0))))).
  {
    assert (Hring : 1 * (1 * ((((p_N * p_W) + ((2) * p_W)) - 1) - ((-1) + ((root0 * p_W) + (root1 * (2))))) - ((3) + (1 * (((-1)) + ((1) * p_N) + ((-1) * out1))) + (1 * (((1) * out0))) + (3 * (((-1)) + ((1) * p_W) + ((-1) * out0))) + (1 * (((-1)) + ((1) * p_N) + ((-1) * out1)) * (((1) * out0))) + (1 * (((-1)) + ((1) * p_N) + ((-1) * out1)) * (((-1)) + ((1) * p_W) + ((-1) * out0))))) = (((((-2))) * (((-1) * out0) + ((1) * root1))) + ((((-1) * p_W)) * (((-1) * out1) + ((1) * root0))))) by ring.
    assert (E0 : (((-1) * out0) + ((1) * root1)) = 0) by lia.
    assert (E1 : (((-1) * out1) + ((1) * root0)) = 0) by lia.
    assert (Hz : (((((-2))) * (((-1) * out0) + ((1) * root1))) + ((((-1) * p_W)) * (((-1) * out1) + ((1) * root0)))) = 0) by (rewrite E0, E1; ring).
    rewrite Hz in Hring. apply Z.mul_eq_0 in Hring.
    destruct Hring as [Hbad | Hzero]; [discriminate | now apply Z.sub_move_0_r].
  }
  assert (Hp0 : 0 <= (3)) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp1 : 0 <= (1 * (((-1)) + ((1) * p_N) + ((-1) * out1)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp2 : 0 <= (1 * (((1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp3 : 0 <= (3 * (((-1)) + ((1) * p_W) + ((-1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp4 : 0 <= (1 * (((-1)) + ((1) * p_N) + ((-1) * out1)) * (((1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp5 : 0 <= (1 * (((-1)) + ((1) * p_N) + ((-1) * out1)) * (((-1)) + ((1) * p_W) + ((-1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hsum : 0 <= 1 * ((((p_N * p_W) + ((2) * p_W)) - 1) - ((-1) + ((root0 * p_W) + (root1 * (2)))))) by (rewrite Hidentity; lia).
  lia.
Qed.
Print Assumptions upper_bound_0.
