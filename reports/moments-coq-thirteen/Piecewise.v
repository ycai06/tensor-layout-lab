From Coq Require Import ZArith List Lia Ring.
From LayoutLab Require Import Guarded.
Import ListNotations.
Open Scope Z_scope.

Record formula := Formula { constant : Z; row_stride : Z; col_stride : Z }.
Definition evaluate f x y := constant f + row_stride f*x + col_stride f*y.
Definition period (bits:Z) := 2^bits.
Definition delta (r c:Z) := Z.lxor c r - c.
Definition swizzled bits pitch x y := pitch*x + xor_forward bits y x.

Lemma decomposes : forall bits pitch x y, 0<=bits ->
  swizzled bits pitch x y =
  pitch*x + y + delta (x mod period bits) (y mod period bits).
Proof.
  intros. unfold swizzled,period,delta. rewrite <- xor_same by assumption.
  unfold xor_backward. ring.
Qed.

Lemma delta_bounds : forall bits r c, 0<=bits ->
  0<=r<period bits -> 0<=c<period bits ->
  1-period bits<=delta r c<=period bits-1.
Proof.
  intros bits r c Hb Hr Hc. unfold period in *.
  pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) Hb) as Hp.
  pose proof (xor_low_field bits c r Hb) as E.
  rewrite (Z.mod_small c _ Hc), (Z.mod_small r _ Hr) in E.
  pose proof (Z.mod_pos_bound (xor_forward bits c r) (2^bits) Hp).
  unfold delta. lia.
Qed.

Lemma delta_attains : forall p d, 0<p -> 1-p<=d<=p-1 ->
  exists r c, 0<=r<p /\ 0<=c<p /\ delta r c=d.
Proof.
  intros p d Hp Hd. destruct (Z_le_gt_dec 0 d).
  - exists d,0. unfold delta. rewrite Z.lxor_0_l. lia.
  - exists (-d),(-d). unfold delta. rewrite Z.lxor_nilpotent. lia.
Qed.

Definition offsets (p:Z) := map (fun n => 1-p+Z.of_nat n) (seq 0 (Z.to_nat (2*p-1))).
Lemma offsets_exact : forall p d, 0<p -> (In d (offsets p) <-> 1-p<=d<=p-1).
Proof.
  intros p d Hp. unfold offsets. rewrite in_map_iff. split.
  - intros [n [E In]]. apply in_seq in In. lia.
  - intros Hd. exists (Z.to_nat (d+p-1)). split; [lia|apply in_seq; lia].
Qed.

Lemma map_inj_nodup : forall (A B:Type) (f:A->B) xs,
  (forall x y, f x = f y -> x=y) -> NoDup xs -> NoDup (map f xs).
Proof.
  intros A B f xs Hf H. induction H; simpl; constructor; auto.
  intro E. apply in_map_iff in E as [y [Eq Yin]]. apply Hf in Eq. subst. contradiction.
Qed.

Lemma offsets_distinct : forall p, NoDup (offsets p).
Proof.
  intro p. unfold offsets. apply map_inj_nodup; [intros; lia|apply seq_NoDup].
Qed.

Definition covers bits pitch h w fs := forall r c,
  0<=r<period bits -> 0<=c<period bits ->
  exists f, In f fs /\ forall x y, 0<=x<h -> 0<=y<w ->
  x mod period bits=r -> y mod period bits=c ->
  evaluate f x y=swizzled bits pitch x y.

Definition canonical p pitch := map (fun d => Formula d pitch 1) (offsets p).

Lemma upper_bound : forall bits pitch h w, 0<=bits ->
  covers bits pitch h w (canonical (period bits) pitch).
Proof.
  intros bits pitch h w Hb r c Hr Hc. exists (Formula (delta r c) pitch 1).
  split.
  - unfold canonical. apply in_map_iff. exists (delta r c). split; [reflexivity|].
    apply offsets_exact; [unfold period; apply Z.pow_pos_nonneg; lia|].
    now apply delta_bounds.
  - intros x y Hx Hy Rx Cy. rewrite decomposes by assumption.
    rewrite Rx,Cy. unfold evaluate. cbn [constant row_stride col_stride]. ring.
Qed.

Lemma plus_period : forall r p, 0<=r<p -> (r+p) mod p=r.
Proof.
  intros. replace (r+p) with (r+1*p) by ring. rewrite Z.mod_add by lia.
  now apply Z.mod_small.
Qed.

Lemma forced : forall bits pitch h w fs, 0<=bits ->
  2*period bits<=h -> 2*period bits<=w -> covers bits pitch h w fs ->
  forall r c, 0<=r<period bits -> 0<=c<period bits ->
  In (Formula (delta r c) pitch 1) fs.
Proof.
  intros bits pitch h w fs Hb Hh Hw Cover r c Hr Hc.
  destruct (Cover r c Hr Hc) as [[d u v] [Hin Fits]].
  pose proof (Z.mod_small _ _ Hr) as R. pose proof (Z.mod_small _ _ Hc) as C.
  pose proof (plus_period _ _ Hr) as Rx. pose proof (plus_period _ _ Hc) as Cy.
  pose proof (Fits r c ltac:(lia) ltac:(lia) R C) as E0.
  pose proof (Fits (r+period bits) c ltac:(lia) ltac:(lia) Rx C) as E1.
  pose proof (Fits r (c+period bits) ltac:(lia) ltac:(lia) R Cy) as E2.
  rewrite decomposes, R, C in E0 by assumption.
  rewrite decomposes, Rx, C in E1 by assumption.
  rewrite decomposes, R, Cy in E2 by assumption.
  unfold evaluate in E0,E1,E2. cbn [constant row_stride col_stride] in E0,E1,E2.
  assert (U:(u-pitch)*period bits=0) by nia.
  assert (V:(v-1)*period bits=0) by nia.
  apply Z.mul_eq_0 in U,V. assert (u=pitch /\ v=1) as [-> ->] by lia.
  assert (d=delta r c) as -> by lia. exact Hin.
Qed.

Theorem minimum_swizzle_formulas : forall bits pitch h w fs, 0<=bits ->
  2*period bits<=h -> 2*period bits<=w -> covers bits pitch h w fs ->
  (Z.to_nat (2*period bits-1)<=length fs)%nat.
Proof.
  intros bits pitch h w fs Hb Hh Hw Hcover.
  assert (HP:0<period bits) by (unfold period; apply Z.pow_pos_nonneg; lia).
  assert (I:incl (offsets (period bits)) (map constant fs)).
  { intros d Hd. apply offsets_exact in Hd; [|exact HP].
    destruct (delta_attains _ _ HP Hd) as [r [c [Hr [Hc E]]]].
    pose proof (forced _ _ _ _ _ Hb Hh Hw Hcover r c Hr Hc) as F.
    rewrite E in F. apply in_map_iff. exists (Formula d pitch 1). auto. }
  pose proof (NoDup_incl_length (offsets_distinct _) I) as L.
  unfold offsets in L. rewrite !length_map,length_seq in L. exact L.
Qed.

Theorem canonical_attains : forall bits pitch h w, 0<=bits ->
  covers bits pitch h w (canonical (period bits) pitch) /\
  length (canonical (period bits) pitch)=Z.to_nat (2*period bits-1).
Proof.
  intros. split; [now apply upper_bound|].
  unfold canonical,offsets. now rewrite !length_map,length_seq.
Qed.

Print Assumptions minimum_swizzle_formulas.
Print Assumptions canonical_attains.

(* Unrestricted guards may choose a different formula at each individual cell. *)
Definition pointwise_covers bits pitch h w fs := forall x y,
  0<=x<h -> 0<=y<w -> exists f, In f fs /\ evaluate f x y=swizzled bits pitch x y.

Lemma incl_or_missing : forall xs bad:list Z, incl xs bad \/
  exists x, In x xs /\ ~In x bad.
Proof.
  intros xs bad. induction xs as [|a xs [All|[x [Hin Hout]]]].
  - left. intros x H. inversion H.
  - destruct (in_dec Z.eq_dec a bad) as [Ha|Ha].
    + left. intros x [<-|Hx]; auto.
    + right. exists a. simpl. auto.
  - right. exists x. simpl. auto.
Qed.

Lemma fresh_integer : forall bad:list Z, exists i,
  0<=i<=Z.of_nat (length bad) /\ ~In i bad.
Proof.
  intro bad. set (test:=map Z.of_nat (seq 0 (S (length bad)))).
  destruct (incl_or_missing test bad) as [All|Missing].
  - assert (ND:NoDup test).
    { unfold test. apply map_inj_nodup; [intros; lia|apply seq_NoDup]. }
    pose proof (NoDup_incl_length ND All) as L.
    unfold test in L. rewrite length_map,length_seq in L. lia.
  - destruct Missing as [i [Hin Hout]]. exists i. split; [|exact Hout].
    unfold test in Hin. apply in_map_iff in Hin as [n [E Hn]].
    apply in_seq in Hn. lia.
Qed.

Definition row_step p pitch f := p*(row_stride f-pitch).
Definition col_step p f := p*(col_stride f-1).
Definition bias pitch r c f :=
  constant f-delta r c+(row_stride f-pitch)*r+(col_stride f-1)*c.
Definition avoid_row p pitch r c f := -(bias pitch r c f)/row_step p pitch f.
Definition avoid_col p pitch r c i f :=
  -(bias pitch r c f+row_step p pitch f*i)/col_step p f.

Lemma residue_grid : forall i r p, 0<=r<p -> (r+p*i) mod p=r.
Proof.
  intros. replace (r+p*i) with (r+i*p) by ring.
  rewrite Z.mod_add by lia. now apply Z.mod_small.
Qed.

Lemma pointwise_forced : forall bits pitch h w fs, 0<=bits ->
  (Z.of_nat (length fs)+1)*period bits<=h ->
  (Z.of_nat (length fs)+1)*period bits<=w ->
  pointwise_covers bits pitch h w fs -> forall r c,
  0<=r<period bits -> 0<=c<period bits ->
  In (Formula (delta r c) pitch 1) fs.
Proof.
  intros bits pitch h w fs Hb Hh Hw Cover r c Hr Hc.
  set (p:=period bits) in *. assert (Hp:0<p) by lia.
  destruct (fresh_integer (map (avoid_row p pitch r c) fs)) as [i [Hi NotRow]].
  destruct (fresh_integer (map (avoid_col p pitch r c i) fs)) as [j [Hj NotCol]].
  rewrite length_map in Hi,Hj.
  assert (Hx:0<=r+p*i<h) by nia. assert (Hy:0<=c+p*j<w) by nia.
  destruct (Cover _ _ Hx Hy) as [f [Hin Agree]].
  rewrite decomposes in Agree by exact Hb. fold p in Agree.
  rewrite !residue_grid in Agree by assumption.
  assert (E:bias pitch r c f+row_step p pitch f*i+col_step p f*j=0).
  { unfold evaluate in Agree. unfold bias,row_step,col_step. nia. }
  assert (V:col_step p f=0).
  { destruct (Z.eq_dec (col_step p f) 0) as [Ok|Nz]; [exact Ok|].
    exfalso. apply NotCol. apply in_map_iff. exists f. split; [|exact Hin].
    unfold avoid_col. replace (-(bias pitch r c f + row_step p pitch f * i))
      with (j*col_step p f) by nia. now apply Z.div_mul. }
  assert (U:row_step p pitch f=0).
  { destruct (Z.eq_dec (row_step p pitch f) 0) as [Ok|Nz]; [exact Ok|].
    exfalso. apply NotRow. apply in_map_iff. exists f. split; [|exact Hin].
    unfold avoid_row. replace (-(bias pitch r c f)) with (i*row_step p pitch f) by nia.
    now apply Z.div_mul. }
  rewrite U,V in E. destruct f as [d u v]. unfold row_step in U. unfold col_step in V.
  cbn [row_stride col_stride] in U,V. apply Z.mul_eq_0 in U,V.
  assert (u=pitch /\ v=1) as [-> ->] by lia.
  unfold bias in E. cbn [constant row_stride col_stride] in E.
  assert (d=delta r c) as -> by nia. exact Hin.
Qed.

Theorem minimum_under_arbitrary_dispatch : forall bits pitch h w fs, 0<=bits ->
  (2*period bits-1)*period bits<=h -> (2*period bits-1)*period bits<=w ->
  pointwise_covers bits pitch h w fs ->
  (Z.to_nat (2*period bits-1)<=length fs)%nat.
Proof.
  intros bits pitch h w fs Hb Hh Hw Cover.
  assert (Hp:0<period bits) by (unfold period; apply Z.pow_pos_nonneg; lia).
  destruct (le_dec (Z.to_nat (2*period bits-1)) (length fs)); [assumption|].
  assert (S:Z.of_nat (length fs)+1<=2*period bits-1) by lia.
  assert (I:incl (offsets (period bits)) (map constant fs)).
  { intros d Hd. apply offsets_exact in Hd; [|assumption].
    destruct (delta_attains _ _ Hp Hd) as [r [c [Hr [Hc E]]]].
    pose proof (pointwise_forced bits pitch h w fs Hb ltac:(nia) ltac:(nia) Cover r c Hr Hc) as F.
    rewrite E in F. apply in_map_iff. exists (Formula d pitch 1). auto. }
  pose proof (NoDup_incl_length (offsets_distinct _) I) as L.
  unfold offsets in L. rewrite !length_map,length_seq in L. exact L.
Qed.

Lemma residue_cover_is_pointwise : forall bits pitch h w fs, 0<=bits ->
  covers bits pitch h w fs -> pointwise_covers bits pitch h w fs.
Proof.
  intros bits pitch h w fs Hb Cover x y Hx Hy.
  assert (Hp:0<period bits) by (unfold period; apply Z.pow_pos_nonneg; lia).
  destruct (Cover _ _ (Z.mod_pos_bound x _ Hp) (Z.mod_pos_bound y _ Hp)) as [f [Hin Agree]].
  exists f. split; [exact Hin|now apply Agree].
Qed.

Print Assumptions minimum_under_arbitrary_dispatch.
Print Assumptions residue_cover_is_pointwise.
