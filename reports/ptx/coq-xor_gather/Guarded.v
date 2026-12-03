From Coq Require Import ZArith Lia Bool Ring.
Open Scope Z_scope.

Definition within (n x:Z) := 0<=x<n.
Definition both {A B} (S:A->Prop) (T:B->Prop) (x:A*B) := S (fst x) /\ T (snd x).
Definition correct {A B} (S:A->Prop) (T:B->Prop)
    (forward:A->B->Prop) (backward:B->option A) :=
  forall y, T y -> forall x, backward y = Some x <-> S x /\ forward x y.
Definition bind {A B C} (g:C->option B) (f:B->option A) (z:C) :=
  match g z with Some y=>f y | None=>None end.
Definition compose {A B C} (T:B->Prop) (r:A->B->Prop) (s:B->C->Prop) x z :=
  exists y, T y /\ r x y /\ s y z.

Theorem correct_compose : forall A B C (S:A->Prop) (T:B->Prop) (U:C->Prop) r s f g,
  correct S T r f -> correct T U s g ->
  correct S U (compose T r s) (bind g f).
Proof.
  intros A B C S T U r s f g Hf Hg z Uz x. unfold bind,compose.
  destruct (g z) as [y|] eqn:E.
  - pose proof (proj1 (Hg z Uz y) E) as [Ty Hy]. rewrite (Hf y Ty x).
    split; [intros [Sx R]; split; [exact Sx|exists y; tauto]|].
    intros [Sx [v [Tv [Rv Hv]]]]. assert (g z=Some v) by (apply Hg; tauto).
    rewrite E in H. inversion H. tauto.
  - split; [discriminate|]. intros [_ [v [Tv [_ Hv]]]].
    assert (g z=Some v) by (apply Hg; tauto). congruence.
Qed.

Definition map_option {A B} (f:A->B) (x:option A) :=
  match x with Some a=>Some (f a) | None=>None end.
Theorem correct_with_context : forall A B C (S:A->Prop) (T:B->Prop) (K:C->Prop) r f,
  correct S T r f ->
  correct (both K S) (both K T)
      (fun x y => fst x=fst y /\ r (snd x) (snd y))
      (fun y => map_option (fun x=>(fst y,x)) (f (snd y))).
Proof.
  intros A B C S T K r f H [c y] [Kc Ty] [d x]. cbn in *.
  unfold both; cbn. destruct (f y) as [v|] eqn:E; cbn.
  - pose proof (proj1 (H y Ty v) E) as [Sv Rv].
    split; [intro Q; inversion Q; subst; tauto|].
    intros [[_ Sx] [-> R]]. assert (f y=Some x) by (apply H; tauto). congruence.
  - split; [discriminate|]. intros [[_ Sx] [_ R]].
    assert (f y=Some x) by (apply H; tauto). congruence.
Qed.

Definition tiles n k := (n+k-1)/k.
Definition tiled k x (y:Z*Z) := fst y=x/k /\ snd y=x mod k.
Definition untile n k (y:Z*Z) :=
  let x:=fst y*k+snd y in if x <? n then Some x else None.

Theorem tile_correct : forall n k, 0<n -> 0<k ->
  correct (within n) (both (within (tiles n k)) (within k)) (tiled k) (untile n k).
Proof.
  intros n k Hn Hk [q r] [Hq Hr] x. unfold tiled,untile,within in *; cbn in *.
  destruct (Z.ltb_spec (q*k+r) n) as [Hin|Hout].
  - split.
    + intros E; inversion E; subst. split; [nia|].
      replace (q*k+r) with (r+q*k) by ring.
      rewrite Z.div_add, Z.mod_add by lia. rewrite Z.div_small, Z.mod_small by lia. lia.
    + intros [_ [-> ->]]. pose proof (Z.div_mod x k ltac:(lia)). f_equal; nia.
  - split; [discriminate|]. intros [Hx [-> ->]]. pose proof (Z.div_mod x k ltac:(lia)). nia.
Qed.

Theorem tile_source_covered : forall n k x, 0<n -> 0<k -> within n x ->
  both (within (tiles n k)) (within k) (x/k, x mod k).
Proof.
  intros n k x Hn Hk Hx. unfold within, both,tiles in *; cbn.
  pose proof (Z.div_mod (n+k-1) k ltac:(lia)).
  pose proof (Z.mod_pos_bound (n+k-1) k Hk).
  split; [split|apply Z.mod_pos_bound; lia].
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; nia.
Qed.

Definition merged k (x:Z*Z) y := y=fst x*k+snd x.
Definition split_index k (y:Z) := Some (y/k,y mod k).
Theorem merge_correct : forall m k, 0<m -> 0<k ->
  correct (both (within m) (within k)) (within (m*k)) (merged k) (split_index k).
Proof.
  intros m k Hm Hk y Hy [q r]. unfold split_index,merged,both,within in *; cbn in *.
  split.
  - intro E; inversion E; subst.
    assert (0<=y/k) by (apply Z.div_pos; lia).
    assert (y/k<m) by (apply Z.div_lt_upper_bound; nia).
    pose proof (Z.mod_pos_bound y k Hk). pose proof (Z.div_mod y k ltac:(lia)). intuition nia.
  - intros [[Hq Hr] ->]. replace (q*k+r) with (r+q*k) by ring.
    rewrite Z.div_add, Z.mod_add by lia. rewrite Z.div_small, Z.mod_small by lia.
    now rewrite Z.add_0_l.
Qed.

Definition padded left x y := y=x+left.
Definition unpad n left y :=
  let x:=y-left in if (0<=?x) && (x<?n) then Some x else None.
Theorem pad_correct : forall n left right, 0<n -> 0<=left -> 0<=right ->
  correct (within n) (within (left+n+right)) (padded left) (unpad n left).
Proof.
  intros n left right Hn Hl Hr y Hy x. unfold unpad,padded,within.
  destruct (Z.leb_spec 0 (y-left)) as [HA|HA], (Z.ltb_spec (y-left) n) as [HB|HB]; cbn;
    split; try discriminate; intros H; try (inversion H; subst; lia); try (f_equal; lia); lia.
Qed.

Definition sliced start step x y :=
  (x-start) mod step=0 /\ y=(x-start)/step.
Definition unslice start step (y:Z) := Some (start+step*y).
Theorem slice_correct : forall n start step count,
  step<>0 -> 0<count -> within n start -> within n (start+step*(count-1)) ->
  correct (within n) (within count) (sliced start step) (unslice start step).
Proof.
  intros n start step count Hstep Hcount Hfirst Hlast y Hy x.
  unfold within,sliced,unslice in *. split.
  - intro E; inversion E; subst x. split.
    + destruct (Z_lt_ge_dec step 0); nia.
    + replace (start+step*y-start) with (y*step) by ring.
      rewrite Z.mod_mul, Z.div_mul by assumption. tauto.
  - intros [_ [Hm ->]]. f_equal. pose proof (Z.div_mod (x-start) step Hstep). lia.
Qed.

Theorem mask_correct : forall A (S:A->Prop) (p:A->bool),
  correct S S (fun x y => x=y /\ p x=true) (fun y=>if p y then Some y else None).
Proof.
  intros A S p y Sy x. destruct (p y) eqn:Py; split; try discriminate.
  - intro E; inversion E; subst; tauto.
  - intros [_ [-> _]]; reflexivity.
  - intros [_ [-> P]]. congruence.
Qed.

Theorem broadcast_correct : forall n,
  correct (within 1) (within n) (fun x _=>x=0) (fun _=>Some 0).
Proof.
  intros n y Hy x. unfold within. split; [intro E; inversion E; lia|intros [_ ->]; reflexivity].
Qed.

Theorem bijection_correct : forall A B (S:A->Prop) (T:B->Prop) (to:A->B) (back:B->A),
  (forall y, T y -> S (back y) /\ to (back y)=y) ->
  (forall x, S x -> back (to x)=x) ->
  correct S T (fun x y=>to x=y) (fun y=>Some (back y)).
Proof.
  intros A B S T to back Hright Hleft y Ty x. split.
  - intro E; inversion E; subst. apply Hright; assumption.
  - intros [Sx <-]. now rewrite Hleft.
Qed.

Definition xor_forward bits x selector := Z.lxor x (selector mod 2^bits).
Definition xor_backward bits x selector :=
  x - x mod 2^bits + Z.lxor (x mod 2^bits) (selector mod 2^bits).

Lemma mask_distributes_xor : forall a b m,
  Z.land (Z.lxor a b) m = Z.lxor (Z.land a m) (Z.land b m).
Proof.
  intros. apply Z.bits_inj. intros i.
  repeat rewrite ?Z.land_spec, ?Z.lxor_spec.
  destruct (Z.testbit a i),(Z.testbit b i),(Z.testbit m i); reflexivity.
Qed.

Lemma xor_high_field : forall bits x s, 0<=bits ->
  xor_forward bits x s / 2^bits = x / 2^bits.
Proof.
  intros bits x s Hb. unfold xor_forward.
  rewrite <- (Z.shiftr_div_pow2 (Z.lxor x (s mod 2^bits)) bits Hb).
  rewrite Z.shiftr_lxor, !Z.shiftr_div_pow2 by assumption.
  rewrite (Z.div_small (s mod 2^bits) (2^bits));
    [apply Z.lxor_0_r | apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia].
Qed.

Lemma xor_low_field : forall bits x s, 0<=bits ->
  (xor_forward bits x s) mod 2^bits = Z.lxor (x mod 2^bits) (s mod 2^bits).
Proof.
  intros bits x s Hb. unfold xor_forward.
  rewrite <- (Z.land_ones (Z.lxor x (s mod 2^bits)) bits Hb).
  rewrite mask_distributes_xor, !Z.land_ones by assumption.
  rewrite Z.mod_mod; [reflexivity|pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) Hb); lia].
Qed.

Lemma xor_same : forall bits x s, 0<=bits -> xor_backward bits x s=xor_forward bits x s.
Proof.
  intros bits x s Hb. unfold xor_backward.
  assert (HB:2^bits<>0) by (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) Hb); lia).
  pose proof (Z.div_mod (xor_forward bits x s) (2^bits) HB).
  rewrite xor_high_field,xor_low_field in H by assumption.
  pose proof (Z.div_mod x (2^bits) HB). lia.
Qed.

Lemma xor_involution : forall bits x s, xor_forward bits (xor_forward bits x s) s=x.
Proof. intros. unfold xor_forward. now rewrite Z.lxor_assoc,Z.lxor_nilpotent,Z.lxor_0_r. Qed.

Lemma xor_within_blocks : forall bits n x s,
  0<=bits -> n mod 2^bits=0 -> within n x -> within n (xor_forward bits x s).
Proof.
  intros bits n x s Hb Hn Hx. unfold within in *.
  assert (HB:0<2^bits) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod n (2^bits) ltac:(lia)) as En. rewrite Hn in En.
  assert (Hq:0<=x/2^bits<n/2^bits).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  pose proof (Z.div_mod (xor_forward bits x s) (2^bits) ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (xor_forward bits x s) (2^bits) HB).
  rewrite xor_high_field in E by assumption. nia.
Qed.

Theorem swizzle_correct : forall bits n width, 0<=bits -> n mod 2^bits=0 ->
  correct (both (within n) (within width)) (both (within n) (within width))
    (fun x y=>snd y=snd x /\ fst y=xor_forward bits (fst x) (snd x))
    (fun y=>Some (xor_backward bits (fst y) (snd y),snd y)).
Proof.
  intros bits n w Hb Hn [y t] [Hy Ht] [x s].
  cbn in *. unfold both; cbn. rewrite xor_same by assumption. split.
  - intro E; injection E as Ex Es; subst x s.
    split.
    + split; [apply xor_within_blocks; assumption|exact Ht].
    + split; [reflexivity|symmetry; apply xor_involution].
  - intros [_ [-> ->]]. now rewrite xor_involution.
Qed.

Print Assumptions correct_compose.
Print Assumptions tile_correct.
Print Assumptions tile_source_covered.
Print Assumptions merge_correct.
Print Assumptions pad_correct.
Print Assumptions slice_correct.
Print Assumptions mask_correct.
Print Assumptions broadcast_correct.
Print Assumptions swizzle_correct.

(* Move a checked operation on a selected local tuple and an untouched
   context back to a concrete static-rank index type. *)
Theorem correct_transport : forall A B A' B' (S:A->Prop) (T:B->Prop)
    (S':A'->Prop) (T':B'->Prop) (split_a:A->A') (join_a:A'->A) (split_b:B->B') r f,
  (forall x, join_a (split_a x)=x) ->
  (forall x, split_a (join_a x)=x) ->
  (forall x, S x <-> S' (split_a x)) ->
  (forall y, T y -> T' (split_b y)) ->
  correct S' T' r f ->
  correct S T (fun x y => r (split_a x) (split_b y))
              (fun y => map_option join_a (f (split_b y))).
Proof.
  intros A B A' B' S T S' T' sa ja sb r f Hleft Hright HS HT Hf y Ty x.
  specialize (Hf (sb y) (HT y Ty)).
  destruct (f (sb y)) as [v|] eqn:E; cbn [map_option].
  - split.
    + intro Eq; injection Eq as <-.
      specialize (Hf v). rewrite HS,Hright. tauto.
    + intros [Sx R]. apply HS in Sx.
      assert (Some v=Some (sa x)) by (apply Hf; tauto).
      injection H as ->. now rewrite Hleft.
  - split; [discriminate|]. intros [Sx R]. apply HS in Sx.
    assert (None=Some (sa x)) by (apply Hf; tauto). discriminate.
Qed.

Lemma correct_identity : forall A (S:A->Prop),
  correct S S (fun x y=>x=y) (fun y=>Some y).
Proof. intros A S y Sy x. split; [intro He; inversion He; subst; auto|intros [_ ->]; reflexivity]. Qed.

Print Assumptions correct_transport.

Definition axis_forward {A B K X Y} (sa:A->K*X) (sb:B->K*Y) (r:X->Y->Prop) a b :=
  fst (sa a)=fst (sb b) /\ r (snd (sa a)) (snd (sb b)).
Definition axis_backward {A B K X Y} (ja:K*X->A) (sb:B->K*Y) (f:Y->option X) b :=
  map_option ja (map_option (fun x=>(fst (sb b),x)) (f (snd (sb b)))).

Theorem correct_axis : forall A B K X Y (S:A->Prop) (T:B->Prop)
    (context:K->Prop) (sx:X->Prop) (ty:Y->Prop)
    (sa:A->K*X) (ja:K*X->A) (sb:B->K*Y) r f,
  (forall x, ja (sa x)=x) -> (forall x, sa (ja x)=x) ->
  (forall x, S x <-> both context sx (sa x)) ->
  (forall y, T y -> both context ty (sb y)) ->
  correct sx ty r f ->
  correct S T (axis_forward sa sb r) (axis_backward ja sb f).
Proof.
  intros. unfold axis_forward,axis_backward.
  apply (correct_transport A B (K*X)%type (K*Y)%type S T
            (both context sx) (both context ty) sa ja sb
            (fun x y=>fst x=fst y /\ r (snd x) (snd y))
            (fun y=>map_option (fun x=>(fst y,x)) (f (snd y)))); try assumption.
  apply correct_with_context; assumption.
Qed.

Theorem observed_exact : forall A B C (S:A->Prop) (T:B->Prop) r f (address:A->C),
 correct S T r f -> forall y, T y -> forall value,
 map_option address (f y)=Some value <-> exists x, S x /\ r x y /\ address x=value.
Proof.
  intros A B C S T r f address H y Ty v. specialize (H y Ty).
  destruct (f y) as [x|] eqn:E; cbn [map_option].
  - split.
    + intros Eq. injection Eq as <-. exists x. specialize (H x); tauto.
    + intros [z [Sz [R <-]]]. assert (Some x=Some z) by (apply H; tauto). congruence.
  - split; [discriminate|]. intros [z [Sz [R _]]]. assert (None=Some z) by (apply H; tauto). discriminate.
Qed.

Print Assumptions correct_axis.
Print Assumptions observed_exact.

Lemma tiles_positive : forall n k, 0<n -> 0<k -> 0<tiles n k.
Proof.
  intros n k Hn Hk. unfold tiles.
  pose proof (Z.div_mod (n+k-1) k ltac:(lia)).
  pose proof (Z.mod_pos_bound (n+k-1) k Hk). nia.
Qed.
