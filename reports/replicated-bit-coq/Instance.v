From Coq Require Import NArith List.
From LayoutLab Require Import BitLinear.
Import ListNotations.
Open Scope N_scope.

Definition columns : list N := [3; 20; 23; 3; 0].
Definition basis : list N := [3; 20].

Theorem rank_parametrization :
  (forall u v, u < 4 -> v < 4 ->
    affine basis 73 u = affine basis 73 v -> u=v) /\
  (forall y, (exists x, x < 32 /\ affine columns 73 x=y) <->
             (exists u, u < 4 /\ affine basis 73 u=y)).
Proof.
  apply (rank_image 5%nat 2%nat columns basis [0; 1; 0; 0; 2; 0; 0] [1; 2; 3; 1; 0] [1; 2] 73);
    first [vm_compute; reflexivity | repeat constructor; vm_compute; reflexivity].
Qed.

Theorem input_claim : 0<32 /\ 7<32 /\ 0<>7 /\
  affine columns 73 0=affine columns 73 7.
Proof. repeat split; vm_compute; discriminate || reflexivity. Qed.

Theorem output_claim : 72<128 /\ forall x, affine columns 73 x<>72.
Proof. split; [ vm_compute; reflexivity | apply (annihilator_missing columns 73 [1; 1; 0; 0; 0; 0; 0] 72);
   vm_compute; discriminate || reflexivity ]. Qed.

Print Assumptions rank_parametrization.
Print Assumptions input_claim.
Print Assumptions output_claim.
