From Coq Require Import ZArith Bool Lia List.
From LayoutLab Require Import Dense Guarded.
Import ListNotations.
Open Scope Z_scope.

(* Dynamic CTA rendezvous epochs. A write may finish anywhere after its
   issuing epoch and is forced complete at ready(k) by the per-thread wait. *)
Definition ready (deferred:bool) k := if deferred then k else 2*k.
Definition issue_after (deferred:bool) slots k :=
  if k <? slots then -1 else if deferred then k-slots+1 else 2*(k-slots)+1.
Definition read_until (deferred:bool) total slots k :=
  if deferred then k+1
  else if k+slots <? total then 2*k+1 else 2*(k+1).
Definition issued (deferred:bool) total slots k :=
  Z.min total (slots+k-(if deferred && (0 <? k) then 1 else 0)).
Definition keep deferred total slots k := issued deferred total slots k-k-1.

Theorem group_wait_covers_tile : forall (deferred:bool) total slots k,
  (if deferred then 2 else 1)<=slots -> 0<=k<total ->
  k+1<=issued deferred total slots k<=total /\
  0<=keep deferred total slots k<slots /\
  issued deferred total slots k-keep deferred total slots k=k+1.
Proof.
  intros [] t s k Hs Hk; unfold keep,issued; cbn [andb] in *;
    destruct (0 <? k) eqn:E; try apply Z.ltb_lt in E; try apply Z.ltb_ge in E;
    destruct (Z.min_spec t (s+k-1)) as [[? M]|[? M]];
    destruct (Z.min_spec t (s+k-0)) as [[? N]|[? N]];
    rewrite ?M,?N; repeat split; lia.
Qed.

Lemma same_residue_separated : forall a b s,
  0<s -> a<b -> a mod s=b mod s -> a+s<=b.
Proof.
  intros a b s Hs Hab E.
  pose proof (Z.div_mod a s ltac:(lia)) as Ha.
  pose proof (Z.div_mod b s ltac:(lia)) as Hb.
  assert (a/s < b/s) by nia. nia.
Qed.

Theorem epochs_protect_reuse : forall (deferred:bool) total slots i j,
  (if deferred then 2 else 1)<=slots -> 0<=i<j -> j<total ->
  i mod slots=j mod slots ->
  issue_after deferred slots i < ready deferred i /\
  ready deferred i < read_until deferred total slots i /\
  read_until deferred total slots i <= issue_after deferred slots j /\
  issue_after deferred slots j < ready deferred j.
Proof.
  intros d t s i j Hs Hij Ht Hmod.
  assert (0<s) by (destruct d; cbn in *; lia).
  pose proof (same_residue_separated i j s ltac:(lia) ltac:(lia) Hmod).
  unfold ready,read_until,issue_after. destruct d;
  repeat match goal with
  | |- context [(?x <? ?y)] => destruct (Z.ltb_spec x y)
  end; repeat split; lia.
Qed.

Definition address bits h w padding lanes slots k r c l :=
  pack [lanes;w+padding;h;slots] [l;xor_forward bits c r;r;k mod slots].
Definition legal h w lanes r c l := within h r /\ within w c /\ within lanes l.

Theorem ring_word_identifies_cell : forall bits h w pad lanes slots i j r c l r' c' l',
  0<=bits -> 0<=pad -> 0<slots -> w mod 2^bits=0 ->
  legal h w lanes r c l -> legal h w lanes r' c' l' ->
  address bits h w pad lanes slots i r c l =
  address bits h w pad lanes slots j r' c' l' ->
  i mod slots=j mod slots /\ r=r' /\ c=c' /\ l=l'.
Proof.
  intros bits h w pad lanes slots i j r c l r' c' l' Hb Hp Hs Hw
      [Hr [Hc Hl]] [Hr' [Hc' Hl']] Eq.
  pose proof (xor_within_blocks bits w c r Hb Hw Hc).
  pose proof (xor_within_blocks bits w c' r' Hb Hw Hc').
  pose proof (Z.mod_pos_bound i slots Hs). pose proof (Z.mod_pos_bound j slots Hs).
  unfold address in Eq.
  assert (E:[l;xor_forward bits c r;r;i mod slots]=[l';xor_forward bits c' r';r';j mod slots]).
  { apply dense_address_injective with (extents:=[lanes;w+pad;h;slots]) (offset:=0).
    1,2: repeat (apply Forall2_cons; [unfold within in *; lia|]); apply Forall2_nil.
    cbn [Z.add]; exact Eq. }
  injection E as El Ex Er Ek. subst r'.
  apply (f_equal (fun x=>xor_forward bits x r)) in Ex. cbn beta in Ex.
  rewrite !xor_involution in Ex. tauto.
Qed.

Print Assumptions group_wait_covers_tile.
Print Assumptions epochs_protect_reuse.
Print Assumptions ring_word_identifies_cell.

Theorem loader_consumer_coordinates : forall height width r c,
  0<height -> 0<width -> 0<=r<height -> 0<=c<width ->
  0<=r*width+c<height*width /\ 0<=c*height+r<height*width /\
  (r*width+c)/width=r /\ (r*width+c) mod width=c /\
  (c*height+r) mod height=r /\ (c*height+r)/height=c.
Proof.
  intros h w r c Hh Hw Hr Hc.
  assert (A:r*w+c=c+r*w) by ring. assert (B:c*h+r=r+c*h) by ring.
  rewrite A,B. rewrite !Z.div_add, !Z.mod_add by lia.
  rewrite (Z.div_small c w),(Z.mod_small c w),(Z.div_small r h),(Z.mod_small r h) by lia.
  repeat split; nia.
Qed.
Print Assumptions loader_consumer_coordinates.
