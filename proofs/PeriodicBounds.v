From Coq Require Import ZArith Bool Lia.
Open Scope Z_scope.

Definition in_class n p r x := 0<=x<n /\ x mod p=r.
Definition last n p r := r + p*((n-1-r)/p).
Definition smallest n p r s := if s <? 0 then last n p r else r.
Definition largest n p r s := if s <? 0 then r else last n p r.

Lemma residue_endpoints : forall n p r, 0<p -> 0<=r<p -> r<n ->
  in_class n p r r /\ in_class n p r (last n p r) /\
  forall x, in_class n p r x -> r<=x<=last n p r.
Proof.
  intros n p r Hp Hr Hn. unfold last,in_class.
  set (q:=(n-1-r)/p).
  assert (Q:0<=q) by (unfold q; apply Z.div_pos; lia).
  pose proof (Z.div_mod (n-1-r) p ltac:(lia)) as D. fold q in D.
  pose proof (Z.mod_pos_bound (n-1-r) p Hp) as R.
  assert (E:(r+p*q) mod p=r).
  { replace (r+p*q) with (r+q*p) by ring. rewrite Z.mod_add by lia. now apply Z.mod_small. }
  split; [split; [lia|now apply Z.mod_small]|].
  split; [split; [nia|exact E]|]. intros x [Hx Rx].
  pose proof (Z.div_mod x p ltac:(lia)) as X. rewrite Rx in X.
  assert (K:0<=x/p) by (apply Z.div_pos; lia).
  assert (U:x/p<=q) by (unfold q; apply Z.div_le_lower_bound; nia).
  split; nia.
Qed.

Lemma signed_extrema : forall n p r s, 0<p -> 0<=r<p -> r<n ->
  in_class n p r (smallest n p r s) /\ in_class n p r (largest n p r s) /\
  forall x, in_class n p r x -> s*smallest n p r s<=s*x<=s*largest n p r s.
Proof.
  intros n p r s Hp Hr Hn.
  destruct (residue_endpoints n p r Hp Hr Hn) as [F [L Range]].
  unfold smallest,largest. destruct (s <? 0) eqn:Sign;
    [apply Z.ltb_lt in Sign|apply Z.ltb_ge in Sign]; repeat split; try assumption;
    try (apply F); try (apply L); specialize (Range _ H); nia.
Qed.

Definition address off s t x y := off+s*x+t*y.
Definition feasible n p r := 0<=r<p /\ r<n.
Theorem periodic_bounds_iff : forall h w p q off s t cap (mask:Z->Z->bool),
  0<p -> 0<q ->
  (forall x y, 0<=x<h -> 0<=y<w -> mask (x mod p) (y mod q)=true ->
      0<=address off s t x y<cap) <->
  (forall r c, feasible h p r -> feasible w q c -> mask r c=true ->
      0<=address off s t (smallest h p r s) (smallest w q c t) /\
      address off s t (largest h p r s) (largest w q c t)<cap).
Proof.
  intros h w p q off s t cap mask Hp Hq. split.
  - intros All r c [R Rh] [C Cw] Live.
    destruct (signed_extrema h p r s Hp R Rh) as [[Lx Rx] [[Ux Sx] _]].
    destruct (signed_extrema w q c t Hq C Cw) as [[Ly Ry] [[Uy Sy] _]].
    split.
    + apply (proj1 (All _ _ Lx Ly ltac:(now rewrite Rx,Ry))).
    + apply (proj2 (All _ _ Ux Uy ltac:(now rewrite Sx,Sy))).
  - intros Corners x y X Y Live.
    pose proof (Z.mod_pos_bound x p Hp) as R. pose proof (Z.mod_pos_bound y q Hq) as C.
    pose proof (Z.div_mod x p ltac:(lia)) as Dx. pose proof (Z.div_mod y q ltac:(lia)) as Dy.
    assert (Qx:0<=x/p) by (apply Z.div_pos; lia).
    assert (Qy:0<=y/q) by (apply Z.div_pos; lia).
    assert (H1:x mod p<h) by nia. assert (H2:y mod q<w) by nia.
    destruct (signed_extrema h p (x mod p) s Hp R H1) as [_ [_ Px]].
    destruct (signed_extrema w q (y mod q) t Hq C H2) as [_ [_ Py]].
    specialize (Px x ltac:(split; auto)). specialize (Py y ltac:(split; auto)).
    specialize (Corners _ _ (conj R H1) (conj C H2) Live). unfold address in *. lia.
Qed.

(* Each admitted shape contains a full period, and increasing width only raises
   the nonnegative row pitch. A single period at the minimum width suffices
   to establish a uniform lower bound for every larger shape. *)
Theorem monotone_pitch_minimum : forall p q base slope t offset (mask:Z->Z->bool),
  0<p -> 0<q -> 0<=base -> 0<=slope -> 0<=t ->
  (forall r c, 0<=r<p -> 0<=c<q -> mask r c=true -> 0<=address offset (base+slope*q) t r c) <->
  (forall h w x y, p<=h -> q<=w -> 0<=x<h -> 0<=y<w ->
    mask (x mod p) (y mod q)=true -> 0<=address offset (base+slope*w) t x y).
Proof.
  intros p q base slope t offset mask Hp Hq B S T. split.
  - intros Min h w x y H W X Y Live.
    pose proof (Z.mod_pos_bound x p Hp) as R. pose proof (Z.mod_pos_bound y q Hq) as C.
    specialize (Min _ _ R C Live). unfold address in *.
    assert (Xq:0<=x/p) by (apply Z.div_pos; lia).
    assert (Yq:0<=y/q) by (apply Z.div_pos; lia).
    pose proof (Z.div_mod x p ltac:(lia)). pose proof (Z.div_mod y q ltac:(lia)).
    assert (U:x mod p<=x) by nia. assert (V:y mod q<=y) by nia.
    assert (G:0<=base+slope*q) by nia.
    assert (J:(base+slope*q)*(x mod p)<=(base+slope*q)*x) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (K:(base+slope*q)*x<=(base+slope*w)*x) by (apply Z.mul_le_mono_nonneg_r; nia).
    nia.
  - intros All r c R C Live. apply (All p q r c); try lia. now rewrite !Z.mod_small by lia.
Qed.

Print Assumptions periodic_bounds_iff.
Print Assumptions monotone_pitch_minimum.
