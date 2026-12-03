From Coq Require Import ZArith Lia Ring.
Open Scope Z_scope.
Theorem boundary_is_read : forall p_B p_T : Z,
    (((-1)) + ((1) * p_B)) >= 0 ->
    (((-1)) + ((1) * p_T)) >= 0 ->
    exists o0 o1 o2 o3 r0 r1 r2 r3 r4 : Z,
      (((-1) * o3) + ((1) * r4)) = 0 /\
      (((-1) * o1) + ((1) * r3)) = 0 /\
      (((-1)) + ((1) * r2)) = 0 /\
      (((-1) * o2) + ((1) * r1)) = 0 /\
      (((-1) * o0) + ((1) * r0)) = 0 /\
      (((1) * o0)) >= 0 /\
      (((-1)) + ((1) * p_B) + ((-1) * o0)) >= 0 /\
      (((1) * o2)) >= 0 /\
      (((-1)) + ((1) * p_T) + ((-1) * o2)) >= 0 /\
      (((-1)) + ((1) * p_B)) >= 0 /\
      (((-1)) + ((1) * p_T)) >= 0 /\
      (((1) * o1)) >= 0 /\
      (((3)) + ((-1) * o1)) >= 0 /\
      (((1) * o3)) >= 0 /\
      (((31)) + ((-1) * o3)) >= 0 /\
      ((0) + ((((((((r0 * p_T) + r1) * (3)) + r2) * (4)) + r3) * (32)) + r4)) = (((p_B * p_T) * (384)) - (128)) - 1.
Proof.
  intros. exists (p_B - (1)), (3), (p_T - (1)), (31), (p_B - (1)), (p_T - (1)), (1), (3), (31).
  repeat split; first [solve [lia] | ring].
Qed.
Print Assumptions boundary_is_read.
