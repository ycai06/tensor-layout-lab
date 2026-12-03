From Coq Require Import NArith List Lia Btauto.
From LayoutLab Require Import BitLinear.
Import ListNotations.
Open Scope N_scope.

Definition owner_columns (low high:nat) :=
  repeat 0 low ++ identity_columns high.

Lemma skip_zero_columns : forall low cs x,
  linear (repeat 0 low ++ cs) x = linear cs (N.shiftr x (N.of_nat low)).
Proof.
  induction low as [|low IH]; intros cs x.
  - cbn [repeat app N.of_nat]. now rewrite N.shiftr_0_r.
  - cbn [repeat app linear].
    replace (if N.odd x then 0 else 0) with 0 by now destruct (N.odd x).
    rewrite N.lxor_0_l, IH, N.div2_spec, N.shiftr_shiftr, Nat2N.inj_succ.
    replace (1+N.of_nat low) with (N.succ (N.of_nat low)) by lia. reflexivity.
Qed.

Lemma owner_is_shift : forall low high x, x<2^(N.of_nat (low+high)) ->
  linear (owner_columns low high) x=N.shiftr x (N.of_nat low).
Proof.
  intros low high x bound. unfold owner_columns. rewrite skip_zero_columns.
  apply identity_action. rewrite N.shiftr_div_pow2.
  apply N.Div0.div_lt_upper_bound. now rewrite Nat2N.inj_add, N.pow_add_r in bound.
Qed.

Lemma affine_composition : forall a b route a0 b0 r0,
  map (linear a) route=b -> N.lxor (linear a r0) a0=b0 ->
  forall x, affine a a0 (affine route r0 x) = affine b b0 x.
Proof.
  intros a b route a0 b0 r0 C O x. unfold affine.
  now rewrite linear_xor, compose_linear, C, N.lxor_assoc, O.
Qed.

(* Matching high bits means staying inside the same physical thread, warp or
   CTA. The count of freely changing low bits may differ across layouts. *)
Theorem valid_route : forall (ls ld h:nat) a b route a0 b0 r0,
  map (linear a) route=b -> N.lxor (linear a r0) a0=b0 ->
  map (linear (owner_columns ls h)) route = owner_columns ld h ->
  linear (owner_columns ls h) r0=0 ->
  Forall (fun c => c<2^(N.of_nat (ls+h))) route -> r0<2^(N.of_nat (ls+h)) ->
  forall y, y<2^(N.of_nat (ld+h)) ->
    let x:=affine route r0 y in
    x<2^(N.of_nat (ls+h)) /\ affine a a0 x=affine b b0 y /\
    N.shiftr x (N.of_nat ls)=N.shiftr y (N.of_nat ld).
Proof.
  intros ls ld h a b route a0 b0 r0 C O M Z B R y Y. cbv zeta.
  assert (bound : affine route r0 y<2^(N.of_nat (ls+h))) by
    (unfold affine; apply xor_bounded; [apply linear_bounded|]; assumption).
  split; [assumption|]. split; [eapply affine_composition; eassumption|].
  rewrite <- (owner_is_shift ls h _ bound), <- (owner_is_shift ld h _ Y).
  unfold affine. now rewrite linear_xor, compose_linear, M, Z, N.lxor_0_r.
Qed.

Fixpoint zip_xor (xs ys:list N) :=
  match xs,ys with x::xt,y::yt => N.lxor x y :: zip_xor xt yt | _,_ => [] end.

Lemma zipped_value : forall xs ys, length xs=length ys -> forall x,
  linear (zip_xor xs ys) x=N.lxor (linear xs x) (linear ys x).
Proof.
  induction xs as [|a xs IH]; intros [|b ys] L x; try discriminate; [reflexivity|].
  cbn [zip_xor linear]. rewrite IH by now injection L.
  destruct (N.odd x); apply N.bits_inj; intro k; repeat rewrite N.lxor_spec;
    rewrite ?N.bits_0; btauto.
Qed.

Definition joint_columns (cs:list N) (lo hi:nat) (m:N) :=
  zip_xor cs (map (fun c => N.shiftl c m) (owner_columns lo hi)).

Lemma joint_value : forall cs off lo hi m x,
  length cs=length (owner_columns lo hi) -> x<2^(N.of_nat (lo+hi)) ->
  affine (joint_columns cs lo hi m) off x =
    N.lxor (affine cs off x) (N.shiftl (N.shiftr x (N.of_nat lo)) m).
Proof.
  intros cs off lo hi m x L X. unfold joint_columns, affine. rewrite zipped_value by now rewrite length_map.
  rewrite (map_linear (fun c => N.shiftl c m) (N.shiftl_0_l m)
    (fun a b => N.shiftl_lxor a b m)).
  rewrite (owner_is_shift lo hi x X). apply N.bits_inj; intro k;
    repeat rewrite N.lxor_spec; btauto.
Qed.

(* A violated parity equation at the destination rules out any source slot,
   even if its selection were allowed to be nonlinear. *)
Theorem no_local_owner : forall cs off lo hi m obs target id,
  length cs=length (owner_columns lo hi) ->
  let joint:=joint_columns cs lo hi m in
  map (linear obs) joint=repeat 0 (length joint) ->
  linear obs (N.lxor target (N.shiftl id m)) <> linear obs off ->
  forall x, x<2^(N.of_nat (lo+hi)) ->
    ~ (affine cs off x=target /\ N.shiftr x (N.of_nat lo)=id).
Proof.
  intros cs off lo hi m obs target id L joint Z D x X [A B].
  apply (annihilator_missing joint off obs (N.lxor target (N.shiftl id m)) Z D x).
  unfold joint. now rewrite joint_value, A, B.
Qed.

Print Assumptions valid_route.
Print Assumptions no_local_owner.
