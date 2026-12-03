From Coq Require Import ZArith Lia Nsatz.

Open Scope Z_scope.

Theorem capacity_0 : forall p_B p_T : Z, 
    (((-1)) + ((1) * p_B)) >= 0 ->
    (((-1)) + ((1) * p_T)) >= 0 ->
    (((p_B * p_T) * (384)) - (128)) >= 0.
Proof.
  intros.
  assert (Hidentity : 1 * (((p_B * p_T) * (384)) - (128)) = ((256) + (384 * (((-1)) + ((1) * p_B))) + (384 * (((-1)) + ((1) * p_T))) + (384 * (((-1)) + ((1) * p_B)) * (((-1)) + ((1) * p_T))))) by ring.
  assert (Hp0 : 0 <= (256)) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp1 : 0 <= (384 * (((-1)) + ((1) * p_B)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp2 : 0 <= (384 * (((-1)) + ((1) * p_T)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp3 : 0 <= (384 * (((-1)) + ((1) * p_B)) * (((-1)) + ((1) * p_T)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hsum : 0 <= 1 * (((p_B * p_T) * (384)) - (128))) by (rewrite Hidentity; lia).
  lia.
Qed.
Print Assumptions capacity_0.

Theorem lower_bound_0 : forall p_B p_T out0 out1 out2 out3 root0 root1 root2 root3 root4 : Z, 
    (((-1) * out3) + ((1) * root4)) = 0 ->
    (((-1) * out1) + ((1) * root3)) = 0 ->
    (((-1)) + ((1) * root2)) = 0 ->
    (((-1) * out2) + ((1) * root1)) = 0 ->
    (((-1) * out0) + ((1) * root0)) = 0 ->
    (((1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_B) + ((-1) * out0)) >= 0 ->
    (((1) * out2)) >= 0 ->
    (((-1)) + ((1) * p_T) + ((-1) * out2)) >= 0 ->
    (((-1)) + ((1) * p_B)) >= 0 ->
    (((-1)) + ((1) * p_T)) >= 0 ->
    (((1) * out1)) >= 0 ->
    (((3)) + ((-1) * out1)) >= 0 ->
    (((1) * out3)) >= 0 ->
    (((31)) + ((-1) * out3)) >= 0 ->
    ((0) + ((((((((root0 * p_T) + root1) * (3)) + root2) * (4)) + root3) * (32)) + root4)) >= 0.
Proof.
  intros.
  assert (Hidentity : 1 * ((0) + ((((((((root0 * p_T) + root1) * (3)) + root2) * (4)) + root3) * (32)) + root4)) = ((128) + (384 * (((1) * out0))) + (384 * (((1) * out2))) + (32 * (((1) * out1))) + (1 * (((1) * out3))) + (384 * (((1) * out0)) * (((1) * out2))) + (384 * (((1) * out0)) * (((-1)) + ((1) * p_T) + ((-1) * out2))))).
  {
    assert (Hring : 1 * (1 * ((0) + ((((((((root0 * p_T) + root1) * (3)) + root2) * (4)) + root3) * (32)) + root4)) - ((128) + (384 * (((1) * out0))) + (384 * (((1) * out2))) + (32 * (((1) * out1))) + (1 * (((1) * out3))) + (384 * (((1) * out0)) * (((1) * out2))) + (384 * (((1) * out0)) * (((-1)) + ((1) * p_T) + ((-1) * out2))))) = (((((1))) * (((-1) * out3) + ((1) * root4))) + ((((32))) * (((-1) * out1) + ((1) * root3))) + ((((128))) * (((-1)) + ((1) * root2))) + ((((384))) * (((-1) * out2) + ((1) * root1))) + ((((384) * p_T)) * (((-1) * out0) + ((1) * root0))))) by ring.
    assert (E0 : (((-1) * out3) + ((1) * root4)) = 0) by lia.
    assert (E1 : (((-1) * out1) + ((1) * root3)) = 0) by lia.
    assert (E2 : (((-1)) + ((1) * root2)) = 0) by lia.
    assert (E3 : (((-1) * out2) + ((1) * root1)) = 0) by lia.
    assert (E4 : (((-1) * out0) + ((1) * root0)) = 0) by lia.
    assert (Hz : (((((1))) * (((-1) * out3) + ((1) * root4))) + ((((32))) * (((-1) * out1) + ((1) * root3))) + ((((128))) * (((-1)) + ((1) * root2))) + ((((384))) * (((-1) * out2) + ((1) * root1))) + ((((384) * p_T)) * (((-1) * out0) + ((1) * root0)))) = 0) by (rewrite E0, E1, E2, E3, E4; ring).
    rewrite Hz in Hring. apply Z.mul_eq_0 in Hring.
    destruct Hring as [Hbad | Hzero]; [discriminate | now apply Z.sub_move_0_r].
  }
  assert (Hp0 : 0 <= (128)) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp1 : 0 <= (384 * (((1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp2 : 0 <= (384 * (((1) * out2)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp3 : 0 <= (32 * (((1) * out1)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp4 : 0 <= (1 * (((1) * out3)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp5 : 0 <= (384 * (((1) * out0)) * (((1) * out2)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp6 : 0 <= (384 * (((1) * out0)) * (((-1)) + ((1) * p_T) + ((-1) * out2)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hsum : 0 <= 1 * ((0) + ((((((((root0 * p_T) + root1) * (3)) + root2) * (4)) + root3) * (32)) + root4))) by (rewrite Hidentity; lia).
  lia.
Qed.
Print Assumptions lower_bound_0.

Theorem upper_bound_0 : forall p_B p_T out0 out1 out2 out3 root0 root1 root2 root3 root4 : Z, 
    (((-1) * out3) + ((1) * root4)) = 0 ->
    (((-1) * out1) + ((1) * root3)) = 0 ->
    (((-1)) + ((1) * root2)) = 0 ->
    (((-1) * out2) + ((1) * root1)) = 0 ->
    (((-1) * out0) + ((1) * root0)) = 0 ->
    (((1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_B) + ((-1) * out0)) >= 0 ->
    (((1) * out2)) >= 0 ->
    (((-1)) + ((1) * p_T) + ((-1) * out2)) >= 0 ->
    (((-1)) + ((1) * p_B)) >= 0 ->
    (((-1)) + ((1) * p_T)) >= 0 ->
    (((1) * out1)) >= 0 ->
    (((3)) + ((-1) * out1)) >= 0 ->
    (((1) * out3)) >= 0 ->
    (((31)) + ((-1) * out3)) >= 0 ->
    (((((p_B * p_T) * (384)) - (128)) - 1) - ((0) + ((((((((root0 * p_T) + root1) * (3)) + root2) * (4)) + root3) * (32)) + root4))) >= 0.
Proof.
  intros.
  assert (Hidentity : 1 * (((((p_B * p_T) * (384)) - (128)) - 1) - ((0) + ((((((((root0 * p_T) + root1) * (3)) + root2) * (4)) + root3) * (32)) + root4))) = ((384 * (((-1)) + ((1) * p_B) + ((-1) * out0))) + (384 * (((-1)) + ((1) * p_T) + ((-1) * out2))) + (32 * (((3)) + ((-1) * out1))) + (1 * (((31)) + ((-1) * out3))) + (384 * (((-1)) + ((1) * p_B) + ((-1) * out0)) * (((1) * out2))) + (384 * (((-1)) + ((1) * p_B) + ((-1) * out0)) * (((-1)) + ((1) * p_T) + ((-1) * out2))))).
  {
    assert (Hring : 1 * (1 * (((((p_B * p_T) * (384)) - (128)) - 1) - ((0) + ((((((((root0 * p_T) + root1) * (3)) + root2) * (4)) + root3) * (32)) + root4))) - ((384 * (((-1)) + ((1) * p_B) + ((-1) * out0))) + (384 * (((-1)) + ((1) * p_T) + ((-1) * out2))) + (32 * (((3)) + ((-1) * out1))) + (1 * (((31)) + ((-1) * out3))) + (384 * (((-1)) + ((1) * p_B) + ((-1) * out0)) * (((1) * out2))) + (384 * (((-1)) + ((1) * p_B) + ((-1) * out0)) * (((-1)) + ((1) * p_T) + ((-1) * out2))))) = (((((-1))) * (((-1) * out3) + ((1) * root4))) + ((((-32))) * (((-1) * out1) + ((1) * root3))) + ((((-128))) * (((-1)) + ((1) * root2))) + ((((-384))) * (((-1) * out2) + ((1) * root1))) + ((((-384) * p_T)) * (((-1) * out0) + ((1) * root0))))) by ring.
    assert (E0 : (((-1) * out3) + ((1) * root4)) = 0) by lia.
    assert (E1 : (((-1) * out1) + ((1) * root3)) = 0) by lia.
    assert (E2 : (((-1)) + ((1) * root2)) = 0) by lia.
    assert (E3 : (((-1) * out2) + ((1) * root1)) = 0) by lia.
    assert (E4 : (((-1) * out0) + ((1) * root0)) = 0) by lia.
    assert (Hz : (((((-1))) * (((-1) * out3) + ((1) * root4))) + ((((-32))) * (((-1) * out1) + ((1) * root3))) + ((((-128))) * (((-1)) + ((1) * root2))) + ((((-384))) * (((-1) * out2) + ((1) * root1))) + ((((-384) * p_T)) * (((-1) * out0) + ((1) * root0)))) = 0) by (rewrite E0, E1, E2, E3, E4; ring).
    rewrite Hz in Hring. apply Z.mul_eq_0 in Hring.
    destruct Hring as [Hbad | Hzero]; [discriminate | now apply Z.sub_move_0_r].
  }
  assert (Hp0 : 0 <= (384 * (((-1)) + ((1) * p_B) + ((-1) * out0)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp1 : 0 <= (384 * (((-1)) + ((1) * p_T) + ((-1) * out2)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp2 : 0 <= (32 * (((3)) + ((-1) * out1)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp3 : 0 <= (1 * (((31)) + ((-1) * out3)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp4 : 0 <= (384 * (((-1)) + ((1) * p_B) + ((-1) * out0)) * (((1) * out2)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hp5 : 0 <= (384 * (((-1)) + ((1) * p_B) + ((-1) * out0)) * (((-1)) + ((1) * p_T) + ((-1) * out2)))) by (repeat first [solve [lia] | apply Z.mul_nonneg_nonneg]).
  assert (Hsum : 0 <= 1 * (((((p_B * p_T) * (384)) - (128)) - 1) - ((0) + ((((((((root0 * p_T) + root1) * (3)) + root2) * (4)) + root3) * (32)) + root4)))) by (rewrite Hidentity; lia).
  lia.
Qed.
Print Assumptions upper_bound_0.
