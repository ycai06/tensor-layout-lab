From Coq Require Import NArith List.
From LayoutLab Require Import BitLinear.
Import ListNotations.
Open Scope N_scope.

Definition columns : list N := [1; 2; 4; 8; 16; 33; 66; 132; 264; 528].
Definition basis : list N := [1; 2; 4; 8; 16; 33; 66; 132; 264; 528].

Theorem rank_parametrization :
  (forall u v, u < 1024 -> v < 1024 ->
    affine basis 0 u = affine basis 0 v -> u=v) /\
  (forall y, (exists x, x < 1024 /\ affine columns 0 x=y) <->
             (exists u, u < 1024 /\ affine basis 0 u=y)).
Proof.
  apply (rank_image 10%nat 10%nat columns basis [1; 2; 4; 8; 16; 33; 66; 132; 264; 528] [1; 2; 4; 8; 16; 32; 64; 128; 256; 512] [1; 2; 4; 8; 16; 32; 64; 128; 256; 512] 0);
    first [vm_compute; reflexivity | repeat constructor; vm_compute; reflexivity].
Qed.

Theorem input_claim : forall x y, x<1024 -> y<1024 ->
  affine columns 0 x=affine columns 0 y -> x=y.
Proof. apply (affine_injective 10%nat columns [1; 2; 4; 8; 16; 33; 66; 132; 264; 528] 0); vm_compute; reflexivity. Qed.

Theorem output_claim : forall y, y<1024 ->
  exists x, x<1024 /\ affine columns 0 x=y.
Proof. apply (affine_surjective 10%nat 10%nat columns 0 [1; 2; 4; 8; 16; 33; 66; 132; 264; 528]);
  first [vm_compute; reflexivity | repeat constructor; vm_compute; reflexivity]. Qed.

Print Assumptions rank_parametrization.
Print Assumptions input_claim.
Print Assumptions output_claim.
