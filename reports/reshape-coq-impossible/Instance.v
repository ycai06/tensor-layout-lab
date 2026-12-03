From Coq Require Import ZArith Bool List Lia Ring.
From LayoutLab Require Import Reshape.
Import ListNotations.
Open Scope Z_scope.
Section Layout.
Definition p0:Z:=(1).
Definition p1:Z:=(170).
Lemma inside_domain : (0)<=p0 /\ (0)<=p1.
Proof. unfold p0,p1; repeat split; nia. Qed.
Definition src:list axis:=[((32),(1));((4),(32));(p1,(384));(p0,(p1 * (384)))].
Definition dst:list Z:=[((p0 * p1) * (128))].
Definition feasible := exists target, map fst target=dst /\ forall i, 0<=i<volume dst -> flat src i=flat target i.
Theorem impossible_instance : ~feasible.
Proof. intro E.
  assert (Hp:positive src) by (unfold src,positive; repeat constructor; vm_compute; discriminate).
  assert (Hd:pos_dims dst) by (unfold dst,pos_dims; repeat constructor; vm_compute; discriminate).
  assert (Sz:volume (map fst src)=volume dst) by reflexivity.
  pose proof (proj1 (reshape_iff src dst Hp Hd Sz) E 128) as P.
  assert (R:1<=128<volume dst) by (split; vm_compute; discriminate || reflexivity).
  assert (C:coefficient (raw 1 src) 128<>0) by (vm_compute; discriminate).
  specialize (P R C). vm_compute in P. intuition discriminate. Qed.
End Layout.
Print Assumptions impossible_instance.
