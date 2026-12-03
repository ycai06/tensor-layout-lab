From Coq Require Import ZArith List Lia.
Import ListNotations.
Open Scope Z_scope.

(* Both lists start at the fastest-varying axis. A row-major layout uses
   reverse(shape) and reverse(index). Forall2 also establishes equal rank. *)
Definition in_box := Forall2 (fun extent index : Z => 0 <= index < extent).

Fixpoint pack (extents indices : list Z) : Z :=
  match extents, indices with
  | extent :: outer, index :: rest => index + pack outer rest * extent
  | _, _ => 0
  end.

Fixpoint unpack (extents : list Z) (address : Z) : list Z :=
  match extents with
  | [] => []
  | extent :: outer => address mod extent :: unpack outer (address / extent)
  end.

Theorem unpack_pack : forall extents indices,
  in_box extents indices -> unpack extents (pack extents indices) = indices.
Proof.
  intros extents indices valid. induction valid as [|d x ds xs Hx Htail IH].
  - reflexivity.
  - cbn [unpack pack]. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia.
    rewrite Z.add_0_l, IH. reflexivity.
Qed.

Theorem dense_address_injective : forall extents left right offset,
  in_box extents left -> in_box extents right ->
  offset + pack extents left = offset + pack extents right -> left = right.
Proof.
  intros ds xs ys offset Hx Hy equality.
  assert (same : pack ds xs = pack ds ys) by lia.
  apply (f_equal (unpack ds)) in same.
  now rewrite (unpack_pack ds xs Hx), (unpack_pack ds ys Hy) in same.
Qed.

(* General composition rule. A masked output has no live read, hence the
   local lemma only needs to distinguish points mapping to Some input. *)
Definition live_injective {A B} (f : A -> option B) :=
  forall x y v, f x = Some v -> f y = Some v -> x = y.

Definition chain {A B C} (f : A -> option B) (g : B -> option C) (x : A) :=
  match f x with Some y => g y | None => None end.

Theorem live_injective_chain : forall A B C (f : A -> option B) (g : B -> option C),
  live_injective f -> live_injective g -> live_injective (chain f g).
Proof.
  unfold live_injective, chain.
  intros A B C f g Hf Hg x y v.
  destruct (f x) as [a|] eqn:Ex, (f y) as [b|] eqn:Ey; try discriminate.
  intros Hx Hy. assert (a=b) by (eapply Hg; eassumption).
  subst b. eapply Hf; eassumption.
Qed.

Print Assumptions dense_address_injective.
Print Assumptions live_injective_chain.
