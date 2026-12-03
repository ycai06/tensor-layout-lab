From Coq Require Import NArith List.

From LayoutLab Require Import BitLinear Routes.

Import ListNotations.

Open Scope N_scope.

Definition source : list N := [1; 0; 0; 0; 0; 0; 0; 0].

Definition destination : list N := [0; 1; 0; 0; 0; 0; 0; 0].

Definition route : list N := [0; 3; 4; 8; 16; 32; 64; 128].
Theorem within_thread : forall y, y < 256 ->
  let x:=affine route 0 y in
  x < 256 /\ affine source 0 x = affine destination 0 y /\
  N.shiftr x 1 = N.shiftr y 1.
Proof.
  apply (valid_route 1%nat 1%nat 7%nat source destination route 0 0 0);
    first [vm_compute; reflexivity | repeat constructor; vm_compute; reflexivity].
Qed.

Print Assumptions within_thread.
