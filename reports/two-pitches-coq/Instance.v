From Coq Require Import ZArith Lia Nsatz.

Open Scope Z_scope.

Theorem paired_live_addresses_0 : forall p_N p_Pitch out0 left0 right0 : Z,
    (((-1) * out0) + ((1) * right0)) = 0 ->
    (((-1) * out0) + ((1) * left0)) = 0 ->
    (((-2)) + ((-1) * p_N) + ((1) * p_Pitch)) >= 0 ->
    (((3)) + ((1) * p_N) + ((-1) * p_Pitch)) >= 0 ->
    (((1) * out0)) >= 0 ->
    (((-1)) + ((1) * p_N) + ((-1) * out0)) >= 0 ->
    ((0) + left0) = ((((p_Pitch - p_N) - (2)) * ((p_Pitch - p_N) - (3))) + right0).
Proof.
  intros.
  assert (Hcover : ((((-1) * out0) + ((1) * right0)) = 0 /\ (((-1) * out0) + ((1) * left0)) = 0 /\ (((-3)) + ((-1) * p_N) + ((1) * p_Pitch)) = 0) \/ ((((-1) * out0) + ((1) * right0)) = 0 /\ (((-1) * out0) + ((1) * left0)) = 0 /\ (((-2)) + ((-1) * p_N) + ((1) * p_Pitch)) = 0)) by lia.
  repeat match goal with H : _ \/ _ |- _ => destruct H end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  first [solve [ring] | nsatz].
Qed.
Print Assumptions paired_live_addresses_0.

