From Coq Require Import NArith List Bool Lia Btauto.
Import ListNotations.
Open Scope N_scope.

(* Column zero is the contribution of the least-significant input bit. *)
Fixpoint linear (columns : list N) (x : N) : N :=
  match columns with
  | [] => 0
  | c :: rest => N.lxor (if N.odd x then c else 0) (linear rest (N.div2 x))
  end.

Definition affine (cs : list N) (off x : N) := N.lxor (linear cs x) off.

Lemma linear_zero : forall cs, linear cs 0 = 0.
Proof. induction cs; [reflexivity|]. cbn [linear N.odd N.div2]; rewrite IHcs; reflexivity. Qed.

Lemma linear_xor : forall cs x y,
  linear cs (N.lxor x y) = N.lxor (linear cs x) (linear cs y).
Proof.
  induction cs as [|c cs IH]; intros x y; [reflexivity|]. cbn [linear].
  replace (N.odd (N.lxor x y)) with (xorb (N.odd x) (N.odd y))
    by (rewrite <- !N.bit0_odd; rewrite N.lxor_spec; reflexivity).
  replace (N.div2 (N.lxor x y)) with (N.lxor (N.div2 x) (N.div2 y))
    by (rewrite !N.div2_spec, N.shiftr_lxor; reflexivity).
  rewrite IH. destruct (N.odd x), (N.odd y); cbn [xorb];
    apply N.bits_inj; intro k; repeat rewrite N.lxor_spec; rewrite ?N.bits_0; btauto.
Qed.

Lemma map_linear : forall (f : N -> N),
  f 0=0 -> (forall a b, f (N.lxor a b)=N.lxor (f a) (f b)) ->
  forall cs x, linear (map f cs) x = f (linear cs x).
Proof.
  intros f F0 Fadd cs. induction cs as [|c cs IH]; intro x; cbn [map linear].
  - symmetry; assumption.
  - rewrite IH, Fadd. destruct (N.odd x); [reflexivity|now rewrite F0].
Qed.

Theorem compose_linear : forall left right x,
  linear right (linear left x) = linear (map (linear right) left) x.
Proof. intros; symmetry; apply map_linear; [apply linear_zero|apply linear_xor]. Qed.

Fixpoint identity_columns (n:nat) : list N :=
  match n with O => [] | S k => 1 :: map N.double (identity_columns k) end.

Lemma double_shift : forall x, N.double x = N.shiftl x 1.
Proof. intro x; rewrite N.double_spec, N.shiftl_mul_pow2; change (2*x=x*2); ring. Qed.

Lemma double_xor : forall a b, N.double (N.lxor a b)=N.lxor (N.double a) (N.double b).
Proof. intros; rewrite !double_shift, N.shiftl_lxor; reflexivity. Qed.

Lemma restore_low : forall x, N.lxor (if N.odd x then 1 else 0) (N.double (N.div2 x)) = x.
Proof. intros [|[p|p|]]; reflexivity. Qed.

Theorem identity_action : forall n x, x < 2 ^ (N.of_nat n) ->
  linear (identity_columns n) x = x.
Proof.
  induction n as [|n IH]; intros x bound.
  - change (x < 1) in bound. assert (x=0) by lia. subst; reflexivity.
  - cbn [identity_columns linear].
    rewrite (map_linear N.double eq_refl double_xor).
    rewrite Nat2N.inj_succ, N.pow_succ_r' in bound.
    pose proof (N.div2_odd x). assert (N.div2 x < 2^(N.of_nat n)) by lia.
    rewrite IH by assumption. apply restore_low.
Qed.

Theorem left_inverse_valid : forall n cs decoder off x,
  map (linear decoder) cs = identity_columns n ->
  x < 2 ^ (N.of_nat n) ->
  affine decoder (linear decoder off) (affine cs off x) = x.
Proof.
  intros n cs decoder off x inverse bound. unfold affine.
  rewrite linear_xor, compose_linear, inverse, identity_action by assumption.
  rewrite N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_r. reflexivity.
Qed.

Theorem affine_injective : forall n cs decoder off,
  map (linear decoder) cs = identity_columns n ->
  forall x y, x < 2 ^ (N.of_nat n) -> y < 2 ^ (N.of_nat n) ->
  affine cs off x = affine cs off y -> x=y.
Proof.
  intros n cs decoder off inverse x y X Y eq.
  apply (f_equal (affine decoder (linear decoder off))) in eq.
  rewrite (left_inverse_valid n cs decoder off x inverse X),
          (left_inverse_valid n cs decoder off y inverse Y) in eq. exact eq.
Qed.

Print Assumptions linear_xor.
Print Assumptions affine_injective.

Lemma pow2_positive : forall w, 0<2^w.
Proof. intro w. assert (2^w<>0) by (apply N.pow_nonzero; discriminate). lia. Qed.

Lemma xor_bounded : forall w a b, a<2^w -> b<2^w -> N.lxor a b<2^w.
Proof.
  intros w a b A B.
  destruct (N.eq_dec a 0) as [->|Az]; [now rewrite N.lxor_0_l|].
  destruct (N.eq_dec b 0) as [->|Bz]; [now rewrite N.lxor_0_r|].
  destruct (N.eq_dec (N.lxor a b) 0) as [->|C]; [apply pow2_positive|].
  apply (N.log2_lt_pow2 a w ltac:(lia)) in A.
  apply (N.log2_lt_pow2 b w ltac:(lia)) in B.
  apply (N.log2_lt_pow2 (N.lxor a b) w (proj1 (N.neq_0_lt_0 _) C)).
  eapply N.le_lt_trans; [apply N.log2_lxor | now apply N.max_lub_lt].
Qed.

Lemma linear_bounded : forall w cs, Forall (fun c => c<2^w) cs ->
  forall x, linear cs x < 2^w.
Proof.
  intros w cs H. induction H as [|c cs Hc Hcs IH]; intro x; cbn [linear].
  - apply pow2_positive.
  - apply xor_bounded; [destruct (N.odd x); [exact Hc | apply pow2_positive] | apply IH].
Qed.

(* A rank certificate supplies a one-to-one parametrization of the image by
   the r-bit cube. The two explicit factorizations give both inclusions. *)
Theorem rank_image : forall (n r:nat) cs basis decoder coordinates embedding off,
  map (linear decoder) basis = identity_columns r ->
  map (linear basis) coordinates = cs ->
  map (linear cs) embedding = basis ->
  Forall (fun coord => coord<2^(N.of_nat r)) coordinates ->
  Forall (fun e => e<2^(N.of_nat n)) embedding ->
  (forall u v, u<2^(N.of_nat r) -> v<2^(N.of_nat r) ->
    affine basis off u=affine basis off v -> u=v) /\
  (forall y,
    (exists x, x<2^(N.of_nat n) /\ affine cs off x=y) <->
    (exists u, u<2^(N.of_nat r) /\ affine basis off u=y)).
Proof.
  intros n r cs basis decoder coords embed off inv onto subset C E. split.
  - apply (affine_injective r basis decoder off inv).
  - intro y; split.
    + intros [x [X H]]. exists (linear coords x). split; [eapply linear_bounded; exact C|].
      unfold affine in *. now rewrite compose_linear, onto.
    + intros [u [U H]]. exists (linear embed u). split; [eapply linear_bounded; exact E|].
      unfold affine in *. now rewrite compose_linear, subset.
Qed.

Print Assumptions rank_image.

Lemma zero_columns : forall n x, linear (repeat 0 n) x=0.
Proof. induction n; intro x; [reflexivity|]. cbn [repeat linear].
  rewrite IHn. destruct (N.odd x); reflexivity.
Qed.

Theorem annihilator_missing : forall cs off observer target,
  map (linear observer) cs = repeat 0 (length cs) ->
  linear observer target <> linear observer off ->
  forall x, affine cs off x <> target.
Proof.
  intros cs off obs target H obs_diff x eq.
  apply (f_equal (linear obs)) in eq. unfold affine in eq.
  rewrite linear_xor, compose_linear, H, zero_columns, N.lxor_0_l in eq.
  apply obs_diff. symmetry. exact eq.
Qed.

Theorem affine_surjective : forall (n m:nat) cs off right,
  map (linear cs) right = identity_columns m ->
  Forall (fun c => c<2^(N.of_nat n)) right ->
  off<2^(N.of_nat m) ->
  forall y, y<2^(N.of_nat m) -> exists x, x<2^(N.of_nat n) /\ affine cs off x=y.
Proof.
  intros n m cs off right I bound O y Y.
  exists (linear right (N.lxor y off)); split.
  - apply linear_bounded; assumption.
  - unfold affine. rewrite compose_linear, I, identity_action by (apply xor_bounded; assumption).
    now rewrite N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_r.
Qed.

Print Assumptions annihilator_missing.
Print Assumptions affine_surjective.
