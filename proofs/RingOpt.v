From Coq Require Import ZArith Lia Bool.
Open Scope Z_scope.

Record phase := Phase { issued:Z; consumed:Z; published:Z }.
Definition start := Phase 0 0 0.
Definition step total slots lag a b :=
  issued a<=issued b<=total /\ issued b<=consumed a+slots /\
  consumed a<=consumed b<=published a /\ published a<=published b<=issued b /\
  (consumed a<consumed b -> lag<=issued b-published a \/ total-consumed b<=issued b-published a).
Definition valid total slots lag (f:nat->phase) :=
  step total slots lag start (f O) /\ forall n, step total slots lag (f n) (f (S n)).

(* Amount that can be consumed after n pre-drain rendezvous. *)
Fixpoint front slots d (n:nat) : Z :=
  match n with O=>0 | S O=>d | S (S k)=>front slots d k+Z.min (2*d) slots end.

Section Frontier.
Variables s d:Z.
Hypothesis Hsd : 0<=d<=s.
Local Notation F := (front s d).
Local Notation M := (Z.min (2*d) s).

Lemma pair_progress : forall n, F (S (S n))=F n+M.
Proof. reflexivity. Qed.
Lemma delta_choice : forall n, F (S n)-F n=d \/ F (S n)-F n=M-d.
Proof.
  induction n as [|n IH]; [left; cbn [front]; lia|].
  rewrite pair_progress. destruct IH; [right|left]; lia.
Qed.
Lemma inc_range : forall n, 0<=F (S n)-F n<=d.
Proof. intro n; destruct (delta_choice n); destruct (Z.min_spec (2*d) s) as [[? E]|[? E]]; lia. Qed.
Lemma recurrence : forall n, F (S (S n))=Z.min (F (S n)+d) (F n+s).
Proof.
  intro n. rewrite pair_progress. destruct (delta_choice n) as [Hd|Hd].
  - replace (F (S n)+d) with (F n+2*d) by lia. symmetry. apply Z.add_min_distr_l.
  - replace (F (S n)+d) with (F n+M) by lia.
    apply eq_sym, Z.min_l. pose proof (Z.le_min_r (2*d) s). lia.
Qed.
End Frontier.

Section Lower.
Variables total slots lag:Z.
Variable f:nat->phase.
Hypothesis V : valid total slots lag f.
Hypothesis Sizes : 0<slots<total.
Hypothesis L : 0<=lag<=slots.
Local Notation D := (slots-lag).
Local Notation F := (front slots D).
Local Notation "'R' n" := (consumed (f n)) (at level 10, n at level 9).
Local Notation N := (total-slots).

Lemma bounded_increment : forall n, R n<N -> R (S n)<=R n+D.
Proof.
  intros n H. destruct V as [_ Vn]. specialize (Vn n). unfold step in Vn.
  destruct Vn as [Hi [Hspace [Hr [Hp Hlag]]]].
  destruct (Z_lt_ge_dec (R n) (R (S n))) as [Hlt|Hge]; [destruct (Hlag Hlt); lia|lia].
Qed.
Lemma two_step : forall n, R (S (S n))<=R n+slots.
Proof.
  intro n. destruct V as [_ Vn]. pose proof (Vn n). pose proof (Vn (S n)).
  unfold step in *; lia.
Qed.

Lemma frontier_dominates : forall n, F n<N -> R n<=F n.
Proof.
  assert (Hsd:0<=D<=slots) by lia.
  assert (H0:R O=0) by (destruct V as [H _]; unfold step,start in H; cbn [consumed published] in H; lia).
  assert (Base:F O<N -> R O<=F O) by (cbn [front]; lia).
  assert (One:F (S O)<N -> R (S O)<=F (S O)).
  { intro. pose proof (bounded_increment O ltac:(lia)). cbn [front]; lia. }
  assert (Both:forall n,(F n<N -> R n<=F n) /\ (F (S n)<N -> R (S n)<=F (S n))).
  { induction n as [|n [IH0 IH1]]; [tauto|]. split; [exact IH1|].
    intro Small. pose proof (inc_range slots D Hsd n).
    pose proof (inc_range slots D Hsd (S n)).
    specialize (IH0 ltac:(lia)); specialize (IH1 ltac:(lia)).
    pose proof (bounded_increment (S n) ltac:(lia)). pose proof (two_step n).
    rewrite (recurrence slots D n). apply Z.min_glb; lia. }
  intro n; exact (proj1 (Both n)).
Qed.

Theorem any_finished_schedule : forall k,
  R (S (S k))=total -> N<=F k.
Proof.
  intros k Hfinished. pose proof (two_step k).
  destruct (Z_lt_ge_dec (F k) N); [pose proof (frontier_dominates k ltac:(lia))|]; lia.
Qed.

Theorem cannot_finish_immediately : R O<total /\ R (S O)<total.
Proof.
  destruct V as [H Hn]; specialize (Hn O).
  unfold step,start in *; cbn [issued consumed published] in *; lia.
Qed.
End Lower.

(* At the first crossing of total-slots, issue/publish the remaining groups,
   then consume them together. All earlier phases realize the frontier. *)
Definition constructed total s d (k n:nat) :=
  if (n<=?k)%nat then Phase (s+front s d (Nat.pred n)) (front s d n)
       (if (n<?k)%nat then front s d (S n) else front s d n)
  else if (n=?S k)%nat then Phase total (front s d k) total else Phase total total total.

Section Upper.
Variables t s l:Z.
Hypothesis sizes : 0<s<t.
Hypothesis depth : 0<=l<s.
Variable k:nat.
Hypothesis positive : (0<k)%nat.
Local Notation D := (s-l).
Local Notation F := (front s D).
Hypothesis first : forall j, (j<k)%nat -> F j<t-s.
Hypothesis reached : t-s<=F k.
Local Notation P := (constructed t s D k).
Lemma prefix_state : forall j, (j<=k)%nat ->
 P j=Phase (s+F (Nat.pred j)) (F j) (if (j<?k)%nat then F (S j) else F j).
Proof. intros j H; unfold constructed. now rewrite (proj2 (Nat.leb_le j k) H). Qed.
Lemma drain_state : P (S k)=Phase t (F k) t.
Proof. unfold constructed. destruct (Nat.leb_spec0 (S k) k); [lia|]. now rewrite Nat.eqb_refl. Qed.
Lemma done_state : forall j, (S k<j)%nat -> P j=Phase t t t.
Proof. intros j H; unfold constructed. destruct (Nat.leb_spec0 j k), (Nat.eqb_spec j (S k)); try lia; reflexivity. Qed.

Theorem construction_valid : valid t s l P /\ consumed (P (S (S k)))=t.
Proof.
  assert (Hsd:0<=D<=s) by lia.
        assert (Fk:F k<=t).
        { destruct k as [|j]; [lia|]. pose proof (first j ltac:(lia)).
          pose proof (inc_range s D Hsd j). lia. }
  split; [split|rewrite done_state by lia; reflexivity].
  - rewrite prefix_state by lia. rewrite (proj2 (Nat.ltb_lt O k) positive).
    unfold step,start; cbn [front Nat.pred issued consumed published]; repeat split; lia.
  - intro n. destruct (Nat.lt_trichotomy n k) as [Early|[->|Late]].
    + rewrite !prefix_state by lia. rewrite (proj2 (Nat.ltb_lt n k) Early).
      pose proof (inc_range s D Hsd n) as In.
      pose proof (inc_range s D Hsd (S n)) as InNext.
      pose proof (first n Early) as Room.
      pose proof (pair_progress s D n) as Pair.
      pose proof (Z.le_min_r (2*D) s) as MaxPair.
      assert (Before:F (Nat.pred n)<=F n).
      { destruct n as [|n]; [cbn [Nat.pred]; lia|]. cbn [Nat.pred].
        pose proof (inc_range s D Hsd n); lia. }
      destruct (Nat.ltb_spec0 (S n) k); unfold step; cbn [Nat.pred issued consumed published];
        repeat split; try lia; intros; left; lia.
    + rewrite prefix_state,drain_state by lia. rewrite Nat.ltb_irrefl.
      assert (Old:F (Nat.pred k)<t-s) by (apply first; lia).
      unfold step; cbn [issued consumed published]. repeat split; lia.
    + destruct (Nat.eq_dec n (S k)) as [->|Hn].
      * rewrite drain_state,done_state by lia.
        unfold step; cbn [issued consumed published]. repeat split; first [lia | intros; right; lia].
      * rewrite !done_state by lia. unfold step; cbn [issued consumed published]. repeat split; lia.
Qed.
End Upper.
Print Assumptions any_finished_schedule.
Print Assumptions construction_valid.

Lemma front_mono : forall s d, 0<=d<=s -> forall a b, (a<=b)%nat -> front s d a<=front s d b.
Proof.
  intros s d Hd a b H; induction H; [lia|]. pose proof (inc_range s d Hd m). lia.
Qed.
Lemma front_pairs : forall s d q,
  front s d (2*q)%nat=Z.of_nat q*Z.min (2*d) s /\
  front s d (S (2*q))=Z.of_nat q*Z.min (2*d) s+d.
Proof.
  intros s d q; induction q as [|q [He Ho]].
  - cbn [Nat.mul Nat.add front Z.of_nat]; split; ring.
  - replace (2*S q)%nat with (S(S(2*q))) by lia.
    rewrite !pair_progress, He, Ho, Nat2Z.inj_succ. split; ring.
Qed.

Definition crossing t s l :=
  let d:=s-l in let m:=Z.min (2*d) s in
  let q:=Z.to_nat ((t-s-1)/m) in
  if (t-s-1) mod m+1 <=? d then S (2*q) else S (S (2*q)).

Lemma crossing_hits_first : forall t s l,
  0<s<t -> 0<=l<s ->
  let k:=crossing t s l in
  (0<k)%nat /\ (forall n,(n<k)%nat -> front s (s-l) n<t-s) /\ t-s<=front s (s-l) k.
Proof.
  intros t s l Hs Hl. unfold crossing. set (d:=s-l).
  set (m:=Z.min (2*d) s).
  assert (Hd:0<d<=s) by (unfold d; lia).
  assert (Hm:0<m) by (unfold m; apply Z.min_glb_lt; lia).
  set (k:=(t-s-1)/m). set (r:=(t-s-1) mod m).
  assert (Hk:0<=k) by (apply Z.div_pos; lia).
  assert (Hr:0<=r<m) by (apply Z.mod_pos_bound; lia).
  assert (Et:t-s=k*m+r+1).
  { pose proof (Z.div_mod (t-s-1) m ltac:(lia)). fold k r in H. nia. }
  pose proof (front_pairs s d (Z.to_nat k)) as [He Ho].
  fold m in He,Ho. rewrite Z2Nat.id in He,Ho by lia.
  destruct (Z.leb_spec (r+1) d); cbv zeta; split; [lia| |lia|]; split.
  - intros n Hn. pose proof (front_mono s d ltac:(lia) n (2*Z.to_nat k)%nat ltac:(lia)). lia.
  - lia.
  - intros n Hn. pose proof (front_mono s d ltac:(lia) n (S (2*Z.to_nat k)) ltac:(lia)). lia.
  - rewrite pair_progress,He. fold m. lia.
Qed.

Theorem exact_minimum : forall t s l, 0<s<t -> 0<=l<s ->
  let k:=crossing t s l in
  valid t s l (constructed t s (s-l) k) /\
  consumed (constructed t s (s-l) k (S (S k)))=t /\
  forall (f:nat->phase) b, valid t s l f -> consumed (f b)=t -> (S (S k)<=b)%nat.
Proof.
  intros t s l Hs Hl k. pose proof (crossing_hits_first t s l Hs Hl) as H.
  change ((0<k)%nat /\ (forall n,(n<k)%nat -> front s (s-l) n<t-s) /\ t-s<=front s (s-l) k) in H.
  destruct H as [Hk [Hbefore Hreach]].
  pose proof (construction_valid t s l Hs Hl k Hk Hbefore Hreach) as [Works Done].
  split; [exact Works|]. split; [exact Done|].
  intros f b Hv Hfinish.
  destruct b as [|[|n]].
  - pose proof (cannot_finish_immediately t s l f Hv Hs); lia.
  - pose proof (cannot_finish_immediately t s l f Hv Hs); lia.
  - destruct (Nat.lt_ge_cases n k); [|lia].
    pose proof (any_finished_schedule t s l f Hv Hs ltac:(lia) n Hfinish).
    pose proof (Hbefore n H); lia.
Qed.

Theorem no_lookahead_room : forall t s l f,
  0<s<t -> s<=l -> valid t s l f -> forall n, consumed (f n)=0.
Proof.
  intros t s l f Hs Hl [V0 Vn] n.
  induction n as [|n IH].
  - unfold step,start in V0. cbn [issued consumed published] in V0; lia.
  - specialize (Vn n). unfold step in Vn. destruct Vn as [Hi [Hroom [Hr [Hp Hlag]]]].
    destruct (Z_lt_ge_dec 0 (consumed (f (S n)))); [destruct (Hlag ltac:(lia)); lia|lia].
Qed.

Theorem one_batch : forall t s l, 0<t<=s -> 0<=l ->
  let f:=fun n=>match n with O=>Phase t 0 t | S _=>Phase t t t end in
  valid t s l f /\ consumed (f (S O))=t /\
  forall g, valid t s l g -> consumed (g O)<>t.
Proof.
  intros t s l Ht Hl. cbv zeta. split; [split|split].
  - unfold step,start; cbn [issued consumed published]. repeat split; lia.
  - intros [|n]; unfold step; cbn [issued consumed published]; repeat split; first [lia|intros; right; lia].
  - reflexivity.
  - intros g [Hg _]. unfold step,start in Hg; cbn [consumed published] in Hg; lia.
Qed.
Print Assumptions exact_minimum.
Print Assumptions no_lookahead_room.
Print Assumptions one_batch.
