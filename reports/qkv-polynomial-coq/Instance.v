From Coq Require Import ZArith Lia Nsatz.

Open Scope Z_scope.

Theorem paired_live_addresses_0 : forall p_B p_T out0 out1 out2 out3 left0 left1 left2 left3 left4 right0 right1 right2 right3 : Z,
    (((-1) * out3) + ((1) * right3)) = 0 ->
    (((-1) * out2) + ((1) * right2)) = 0 ->
    (((-1) * out1) + ((1) * right1)) = 0 ->
    (((-1) * out0) + ((1) * right0)) = 0 ->
    (((-1) * out3) + ((1) * left4)) = 0 ->
    (((-1) * out1) + ((1) * left3)) = 0 ->
    (((-1)) + ((1) * left2)) = 0 ->
    (((-1) * out2) + ((1) * left1)) = 0 ->
    (((-1) * out0) + ((1) * left0)) = 0 ->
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
    ((0) + ((((((((left0 * p_T) + left1) * (3)) + left2) * (4)) + left3) * (32)) + left4)) = ((128) + ((right0 * (p_T * (384))) + (right1 * (32)) + (right2 * (384)) + (right3 * (1)))).
Proof.
  intros.
  assert (Hcover : ((((-1) * out3) + ((1) * right3)) = 0 /\ (((-1) * out2) + ((1) * right2)) = 0 /\ (((-1) * out1) + ((1) * right1)) = 0 /\ (((-1) * out0) + ((1) * right0)) = 0 /\ (((-1) * out3) + ((1) * left4)) = 0 /\ (((-1) * out1) + ((1) * left3)) = 0 /\ (((-1)) + ((1) * left2)) = 0 /\ (((-1) * out2) + ((1) * left1)) = 0 /\ (((-1) * out0) + ((1) * left0)) = 0)) by lia.
  repeat match goal with H : _ \/ _ |- _ => destruct H end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  first [solve [ring] | nsatz].
Qed.
Print Assumptions paired_live_addresses_0.

