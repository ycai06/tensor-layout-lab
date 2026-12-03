From Coq Require Import ZArith Lia Ring.
Open Scope Z_scope.

Definition rectangle_collision (h w a b : Z) : Prop :=
  exists i j k l,
    0 <= i < h /\ 0 <= j < w /\ 0 <= k < h /\ 0 <= l < w /\
    (i <> k \/ j <> l) /\ a*i + b*j = a*k + b*l.

Lemma realizes_difference : forall n d, Z.abs d < n ->
  exists x y, 0 <= x < n /\ 0 <= y < n /\ x-y=d.
Proof.
  intros n d Hd. apply Z.abs_lt in Hd.
  destruct (Z_le_dec 0 d).
  - exists d,0. lia.
  - exists 0,(-d). lia.
Qed.

Lemma primitive_axis_bound : forall a b x y,
  Z.gcd a b = 1 -> a*x+b*y=0 -> (x<>0 \/ y<>0) -> Z.abs b <= Z.abs x.
Proof.
  intros a b x y Hg Heq Hdiff.
  destruct (Z.eq_dec x 0) as [->|Hx].
  - assert (b=0) by (destruct Hdiff; nia). subst; reflexivity.
  - assert (Hd : (b | a*x)) by (exists (-y); nia).
    assert (Hbx : (b | x)).
    { apply Z.gauss with a; [exact Hd|now rewrite Z.gcd_comm]. }
    destruct Hbx as [k Hk].
    assert (k<>0) by (intro H; subst k; lia).
    apply Z.abs_pos in H. rewrite Hk, Z.abs_mul.
    pose proof (Z.abs_nonneg b). nia.
Qed.

Theorem primitive_rectangle : forall h w a b, Z.gcd a b = 1 ->
  rectangle_collision h w a b <-> Z.abs b < h /\ Z.abs a < w.
Proof.
  intros h w a b Hg. split.
  - intros (i & j & k & l & Hi & Hj & Hk & Hl & Hdiff & Heq).
    assert (Hlin : a*(i-k)+b*(j-l)=0) by nia.
    assert (Hdif : i-k<>0 \/ j-l<>0) by (destruct Hdiff; [left|right]; lia).
    pose proof (primitive_axis_bound a b (i-k) (j-l) Hg Hlin Hdif) as Hrow.
    assert (Hcol : Z.abs a <= Z.abs (j-l)).
    { apply primitive_axis_bound with (a:=b) (y:=i-k);
      [now rewrite Z.gcd_comm|lia|tauto]. }
    assert (Z.abs (i-k)<h) by (apply Z.abs_lt; lia).
    assert (Z.abs (j-l)<w) by (apply Z.abs_lt; lia). lia.
  - intros [Hb Ha].
    destruct (realizes_difference h b Hb) as (i & k & Hi & Hk & Hik).
    rewrite <- Z.abs_opp in Ha.
    destruct (realizes_difference w (-a) Ha) as (j & l & Hj & Hl & Hjl).
    exists i,j,k,l. repeat split; try lia.
    + destruct (Z.eq_dec i k) as [E|E]; [right|now left].
      intro F. assert (a=0 /\ b=0) by lia. destruct H as [-> ->]. discriminate.
Qed.

Lemma rectangle_scale : forall h w g a b, g <> 0 ->
  rectangle_collision h w (g*a) (g*b) <-> rectangle_collision h w a b.
Proof.
  intros h w g a b Hg. split;
    intros (i & j & k & l & Hi & Hj & Hk & Hl & Hdiff & Heq);
    exists i,j,k,l; repeat split; try lia; try assumption.
  - apply (Z.mul_reg_l _ _ g); [assumption|]. nia.
  - nia.
Qed.

Lemma exact_gcd_quotient : forall x g, g<>0 -> (g|x) -> x = g*(x/g).
Proof.
  intros x g Hg [k ->]. rewrite Z.div_mul by assumption. ring.
Qed.

Theorem rectangle_gcd_test : forall h w a b, 0<h -> 0<w ->
  rectangle_collision h w a b <->
  if Z.eqb (Z.gcd a b) 0 then (1<h \/ 1<w)
  else Z.abs (b / Z.gcd a b) < h /\ Z.abs (a / Z.gcd a b) < w.
Proof.
  intros h w a b Hh Hw.
  destruct (Z.eqb_spec (Z.gcd a b) 0) as [Hz|Hnz].
  - apply Z.gcd_eq_0 in Hz as [-> ->]. split.
    + intros (i & j & k & l & Hi & Hj & Hk & Hl & Hneq & _).
      destruct Hneq; [left|right]; lia.
    + intros [HR|HC].
      * exists 0,0,1,0; repeat split; try lia.
      * exists 0,0,0,1; repeat split; try lia.
  - set (g := Z.gcd a b) in *.
    pose proof (exact_gcd_quotient a g Hnz (Z.gcd_divide_l a b)) as Ha.
    pose proof (exact_gcd_quotient b g Hnz (Z.gcd_divide_r a b)) as Hb.
    pose proof (Z.gcd_div_gcd a b g Hnz eq_refl) as Hcop.
    transitivity (rectangle_collision h w (a/g) (b/g)).
    + rewrite <- (rectangle_scale h w g (a/g) (b/g) Hnz).
      now rewrite <- Ha, <- Hb.
    + now apply primitive_rectangle.
Qed.

Print Assumptions rectangle_gcd_test.

Lemma short_rows : forall h w a b, b<>0 ->
  (forall d, 0<d<h -> ~ (b|a*d)) ->
  ~ rectangle_collision h w a b.
Proof.
  intros h w a b Hb HD (i & j & k & l & Hi & Hj & Hk & Hl & Hdiff & Heq).
  destruct (Z_lt_ge_dec i k) as [L|G].
  - apply (HD (k-i)); [lia|]. exists (j-l). nia.
  - destruct (Z.eq_dec i k) as [->|N].
    + destruct Hdiff; nia.
    + apply (HD (i-k)); [lia|]. exists (l-j). nia.
Qed.

Definition stored_collision h w a b offset :=
  exists i j k l, 0<=i<h /\ 0<=j<w /\ 0<=k<h /\ 0<=l<w /\
    (i<>k \/ j<>l) /\ offset+a*i+b*j = offset+a*k+b*l.

Lemma stored_rectangle : forall h w a b o,
  stored_collision h w a b o <-> rectangle_collision h w a b.
Proof.
  intros. split;
   intros (i & j & k & l & Hi & Hj & Hk & Hl & Hdiff & Heq);
   exists i,j,k,l; repeat split; try lia; assumption.
Qed.

Print Assumptions short_rows.
Print Assumptions stored_rectangle.
