From Coq Require Import List Arith Lia.
Import ListNotations.

(* A cell stands for one physical frame/lane. Every operation transfers the
   complete vector. Distinct tags model distinguishable arbitrary inputs. *)
Inductive tag := Initial (cell:nat) | Appended (logical_token:nat).
Definition demand := (nat * tag)%type.
Definition consistent (xs:list demand) :=
  forall d a b, In (d,a) xs -> In (d,b) xs -> a=b.
Definition satisfies (memory:nat->tag) (xs:list demand) :=
  forall d a, In (d,a) xs -> memory d=a.

Fixpoint lookup (d:nat) (xs:list demand) : tag :=
  match xs with
  | [] => Initial d
  | (e,a)::tail => if Nat.eq_dec d e then a else lookup d tail
  end.

Theorem realizable_exactly_when_consistent : forall xs,
  (exists memory, satisfies memory xs) <-> consistent xs.
Proof.
  intros xs. split.
  - intros [memory H] d a b Ha Hb.
    rewrite <- (H d a Ha), <- (H d b Hb). reflexivity.
  - intros H. exists (fun d=>lookup d xs).
    intros d a Ha. induction xs as [|[e b] rest IH]; [contradiction|].
    cbn [lookup]. destruct (Nat.eq_dec d e) as [->|Hne].
    + eapply H; [now left|exact Ha].
    + apply IH.
      * intros t p q Hp Hq. eapply H; right; eassumption.
      * destruct Ha as [E|Hin]; [congruence|assumption].
Qed.

Definition copy := (nat*nat)%type. (* destination, initial source *)
Fixpoint after_copies (copies:list copy) (d:nat) : nat :=
  match copies with
  | [] => d
  | (dst,src)::tail => if Nat.eq_dec d dst then src else after_copies tail d
  end.

Lemma untouched_cell : forall copies d,
  ~ In d (map fst copies) -> after_copies copies d=d.
Proof.
  induction copies as [|[dst src] rest IH]; intros d H; [reflexivity|].
  cbn in *. destruct (Nat.eq_dec d dst); [subst; tauto|apply IH; tauto].
Qed.

Definition implements (copies required:list copy) :=
  forall d s, In (d,s) required -> after_copies copies d=s.

Theorem distinct_moved_cells_lower_bound : forall required copies,
  NoDup (map fst required) ->
  (forall d s, In (d,s) required -> d<>s) ->
  implements copies required ->
  length required <= length copies.
Proof.
  intros req writes Huniq Hd Himpl.
  assert (Hin:incl (map fst req) (map fst writes)).
  { intros d H. apply in_map_iff in H as [[cell src] [E Href]]. cbn in E. subst d.
    destruct (in_dec Nat.eq_dec cell (map fst writes)); [assumption|].
    specialize (Himpl _ _ Href).
    rewrite untouched_cell in Himpl by assumption. exact (False_ind _ (Hd _ _ Href Himpl)). }
  pose proof (NoDup_incl_length Huniq Hin). now repeat rewrite length_map in H.
Qed.

Theorem canonical_copies_implement : forall req,
  NoDup (map fst req) -> implements req req.
Proof.
  induction req as [|[dst src] tail IH]; intros Hnd d s Hin; [contradiction|].
  inversion Hnd as [|? ? Habs Htail]; subst. cbn [after_copies].
  destruct (Nat.eq_dec d dst) as [->|Hne].
  - destruct Hin as [E|Hin]; [now inversion E|].
    exfalso. apply Habs. apply in_map_iff. exists (dst,s); auto.
  - apply IH; [assumption|]. destruct Hin as [E|Hin]; [congruence|assumption].
Qed.

Print Assumptions realizable_exactly_when_consistent.
Print Assumptions distinct_moved_cells_lower_bound.
Print Assumptions canonical_copies_implement.
