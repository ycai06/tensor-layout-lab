From Coq Require Import NArith List.

From LayoutLab Require Import BitLinear Routes.

Import ListNotations.

Open Scope N_scope.

Definition source : list N := [1; 32; 512; 2; 4; 8; 64; 128; 16; 256].

Definition destination : list N := [1; 32; 512; 16; 4; 8; 64; 128; 2; 256].

Theorem impossible_within_thread : 8 < 1024 /\ forall x, x < 1024 ->
  ~ (affine source 0 x = (affine destination 0 8) /\ N.shiftr x 3 = (N.shiftr 8 3)).
Proof.
  split; [vm_compute; reflexivity | ].
  apply (no_local_owner source 0 3%nat 7%nat 10 [0; 1; 0; 0; 0; 0; 0; 0; 0; 0; 1; 0; 0; 0; 0; 0; 0] (affine destination 0 8) (N.shiftr 8 3));
    vm_compute; discriminate || reflexivity.
Qed.

Print Assumptions impossible_within_thread.

Theorem impossible_within_warp : 8 < 1024 /\ forall x, x < 1024 ->
  ~ (affine source 0 x = (affine destination 0 8) /\ N.shiftr x 8 = (N.shiftr 8 8)).
Proof.
  split; [vm_compute; reflexivity | ].
  apply (no_local_owner source 0 8%nat 2%nat 10 [0; 0; 0; 0; 1; 0; 0; 0; 0; 0; 1; 0] (affine destination 0 8) (N.shiftr 8 8));
    vm_compute; discriminate || reflexivity.
Qed.

Print Assumptions impossible_within_warp.

Definition route : list N := [1; 2; 4; 256; 16; 32; 64; 128; 8; 512].
Theorem within_cta : forall y, y < 1024 ->
  let x:=affine route 0 y in
  x < 1024 /\ affine source 0 x = affine destination 0 y /\
  N.shiftr x 10 = N.shiftr y 10.
Proof.
  apply (valid_route 10%nat 10%nat 0%nat source destination route 0 0 0);
    first [vm_compute; reflexivity | repeat constructor; vm_compute; reflexivity].
Qed.

Print Assumptions within_cta.
