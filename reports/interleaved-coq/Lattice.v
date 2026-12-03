From Coq Require Import ZArith List Lia.
From LayoutLab Require Import Dense Strided.
Import ListNotations.
Open Scope Z_scope.

Fixpoint stride_gcd (ss : list Z) : Z :=
  match ss with [] => 0 | s::tail => Z.gcd s (stride_gcd tail) end.

Lemma linear_combination_multiple : forall ss xs, (stride_gcd ss | weighted ss xs).
Proof.
  induction ss as [|s ss IH]; intros [|x xs]; cbn [stride_gcd weighted];
    try apply Z.divide_0_r.
  apply Z.divide_add_r.
  - apply Z.divide_mul_r. apply Z.gcd_divide_l.
  - eapply Z.divide_trans; [apply Z.gcd_divide_r | apply IH].
Qed.

Lemma all_weighted_spread : forall ns xs, in_box ns xs ->
  forall ys ss, in_box ns ys ->
  Z.abs (weighted ss xs - weighted ss ys) <= spread ns ss.
Proof.
  intros ns xs HX. induction HX as [|n x ns xs Hx HX IH];
    intros ys ss HY; inversion HY as [|ny y nsy yt Hy HYt]; subst;
    destruct ss as [|s ss]; cbn [weighted spread]; try (cbn; lia).
  specialize (IH _ ss HYt).
  replace (x*s+weighted ss xs-(y*s+weighted ss yt))
    with ((x-y)*s+(weighted ss xs-weighted ss yt)) by ring.
  eapply Z.le_trans; [apply Z.abs_triangle|].
  rewrite Z.abs_mul. assert (Z.abs (x-y) <= n-1) by (apply Z.abs_le; lia).
  pose proof (Z.abs_nonneg s); nia.
Qed.

(* Every inner difference belongs to a bounded subset of the multiples of
   the inner stride gcd. Discard the current axis when zero is the only
   feasible digit difference. *)
Inductive distinguishable : list Z -> list Z -> Prop :=
| distinguishable_nil : distinguishable [] []
| distinguishable_cons : forall n ns s ss,
    distinguishable ns ss ->
    (forall j k : Z, -n < j < n ->
       - spread ns ss <= j*s <= spread ns ss ->
       j*s = k * stride_gcd ss -> j=0) ->
    distinguishable (n::ns) (s::ss).

Theorem lattice_address_injective : forall ns ss, distinguishable ns ss ->
  forall xs ys offset, in_box ns xs -> in_box ns ys ->
  offset + weighted ss xs = offset + weighted ss ys -> xs = ys.
Proof.
  intros ns ss H. induction H as [|n ns s ss H IH rule];
    intros xs ys off HX HY E;
    inversion HX as [|nx x nsx xt Hx Hxt]; subst;
    inversion HY as [|ny y nsy yt Hy Hyt]; subst.
  - reflexivity.
  - cbn [weighted] in E.
    assert (D : (x-y)*s = weighted ss yt-weighted ss xt) by nia.
    pose proof (all_weighted_spread ns yt Hyt xt ss Hxt) as span.
    pose proof (Z.divide_sub_r _ _ _ (linear_combination_multiple ss yt)
                                     (linear_combination_multiple ss xt)) as [k K].
    rewrite <- D in span, K. apply Z.abs_le in span.
    assert (x-y=0) by (eapply rule; [lia | exact span | exact K]).
    assert (x=y) by lia. subst y. f_equal.
    eapply IH with (offset:=0); try eassumption; lia.
Qed.

Print Assumptions lattice_address_injective.
