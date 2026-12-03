From Coq Require Import ZArith List Lia.
From LayoutLab Require Import Dense.
Import ListNotations.
Open Scope Z_scope.

(* Axes are ordered slowest first. A signed stride need only separate
   adjacent translates of the entire inner address span. *)
Fixpoint weighted (strides coords : list Z) : Z :=
  match strides, coords with
  | s :: ss, x :: xs => x*s + weighted ss xs
  | _, _ => 0
  end.

Fixpoint spread (extents strides : list Z) : Z :=
  match extents, strides with
  | n :: ns, s :: ss => (n-1)*Z.abs s + spread ns ss
  | _, _ => 0
  end.

Inductive separated : list Z -> list Z -> Prop :=
| separated_nil : separated [] []
| separated_cons : forall n ns s ss, separated ns ss ->
    (n=1 \/ spread ns ss < Z.abs s) -> separated (n::ns) (s::ss).

Lemma weighted_spread : forall ns ss, separated ns ss ->
  forall xs ys, in_box ns xs -> in_box ns ys ->
  Z.abs (weighted ss xs - weighted ss ys) <= spread ns ss.
Proof.
  intros ns ss HS. induction HS as [|n ns s ss HS IH Hsep]; intros xs ys HX HY;
    inversion HX as [|nx x nsx xt Hx Hxt]; subst;
    inversion HY as [|ny y nsy yt Hy Hyt]; subst.
  - cbn. lia.
  - specialize (IH _ _ Hxt Hyt). cbn [weighted spread].
    replace (x*s+weighted ss xt-(y*s+weighted ss yt))
      with ((x-y)*s+(weighted ss xt-weighted ss yt)) by ring.
    eapply Z.le_trans; [apply Z.abs_triangle|].
    rewrite Z.abs_mul. assert (Z.abs (x-y) <= n-1) by (apply Z.abs_le; lia).
    pose proof (Z.abs_nonneg s); nia.
Qed.

Theorem separated_address_injective : forall ns ss, separated ns ss ->
  forall xs ys offset, in_box ns xs -> in_box ns ys ->
  offset+weighted ss xs=offset+weighted ss ys -> xs=ys.
Proof.
  intros ns ss HS. induction HS as [|n ns s ss HS IH Hsep]; intros xs ys off HX HY E;
    inversion HX as [|nx x nsx xt Hx Hxt]; subst;
    inversion HY as [|ny y nsy yt Hy Hyt]; subst.
  - reflexivity.
  - cbn [weighted] in E. assert (x=y).
    { destruct Hsep as [->|gap]; [lia|].
      pose proof (weighted_spread _ _ HS _ _ Hxt Hyt) as bound.
      assert (diff : (x-y)*s = weighted ss yt-weighted ss xt) by nia.
      apply (f_equal Z.abs) in diff. rewrite Z.abs_mul in diff.
      replace (weighted ss yt-weighted ss xt) with (-(weighted ss xt-weighted ss yt)) in diff by ring. rewrite Z.abs_opp in diff.
      destruct (Z.eq_dec x y); [assumption|].
      assert (0 < Z.abs (x-y)) by (apply Z.abs_pos; lia).
      pose proof (Z.abs_nonneg s); nia. }
    subst y. f_equal. eapply IH with (offset:=0); try eassumption; lia.
Qed.

Print Assumptions separated_address_injective.
