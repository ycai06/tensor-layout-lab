From Coq Require Import ZArith Lia.
Open Scope Z_scope.

Definition aligned_floor (v x : Z) := x - (x mod v).
Definition aligned_ceil (v x : Z) := x + ((-x) mod v).

Lemma floor_bounds : forall v x, 0 < v ->
  aligned_floor v x <= x < aligned_floor v x + v.
Proof.
  intros v x V. unfold aligned_floor. pose proof (Z.mod_pos_bound x v V). lia.
Qed.

Lemma floor_aligned : forall v x, 0 < v -> (v | aligned_floor v x).
Proof.
  intros v x V. exists (x / v). unfold aligned_floor.
  pose proof (Z.div_mod x v ltac:(lia)). nia.
Qed.

Lemma next_multiple : forall v a b, 0 < v -> (v | a) -> (v | b) ->
  a < b -> a+v <= b.
Proof.
  intros v a b V [ka A] [kb B] bound.
  assert (ka < kb) by nia. nia.
Qed.

Lemma greatest_aligned : forall v x a, 0 < v -> (v | a) -> a <= x ->
  a <= aligned_floor v x.
Proof.
  intros v x a V Ha bound.
  destruct (Z_le_gt_dec a (aligned_floor v x)); [assumption|].
  pose proof (next_multiple _ _ _ V (floor_aligned v x V) Ha ltac:(lia)).
  pose proof (floor_bounds v x V). lia.
Qed.

Lemma ceil_relation : forall v x, aligned_ceil v x = -aligned_floor v (-x).
Proof. unfold aligned_ceil, aligned_floor. intros; ring. Qed.

Lemma ceil_aligned : forall v x, 0 < v -> (v | aligned_ceil v x).
Proof.
  intros v x V. rewrite ceil_relation, Z.divide_opp_r. apply floor_aligned; assumption.
Qed.

Lemma least_aligned : forall v x a, 0 < v -> (v | a) -> x <= a ->
  aligned_ceil v x <= a.
Proof.
  intros v x a V Ha bound. rewrite ceil_relation.
  assert (Hna : (v | -a)) by (apply Z.divide_opp_r; assumption).
  pose proof (greatest_aligned v (-x) (-a) V Hna ltac:(lia)). lia.
Qed.

Lemma aligned_plus_width : forall v a, (v | a) -> (v | a+v).
Proof. intros v a Ha; apply Z.divide_add_r; [assumption|apply Z.divide_refl]. Qed.

Definition full_block (v lo hi p : Z) :=
  lo <= aligned_floor v p /\ aligned_floor v p + v <= hi.

Theorem full_block_iff : forall v lo hi p, 0 < v ->
  full_block v lo hi p <-> aligned_ceil v lo <= p < aligned_floor v hi.
Proof.
  intros v lo hi p V. unfold full_block.
  pose proof (floor_bounds v p V) as B.
  pose proof (floor_aligned v p V) as A. split.
  - intros [L R]. pose proof (least_aligned _ _ _ V A L).
    pose proof (greatest_aligned _ _ _ V (aligned_plus_width _ _ A) R). lia.
  - intros [L R]. pose proof (greatest_aligned _ _ _ V (ceil_aligned _ _ V) L).
    pose proof (Z.mod_pos_bound (-lo) v V).
    pose proof (next_multiple _ _ _ V A (floor_aligned v hi V) ltac:(lia)).
    pose proof (floor_bounds v hi V). unfold aligned_ceil in *. lia.
Qed.

(* Exactly one scalar prefix, full-vector body, or scalar tail owns p.
   The guard on the tail matters when a narrow row contains no full block. *)
Theorem exact_ownership : forall v lo hi p, 0 < v ->
  let prefix := p < aligned_ceil v lo in
  let body := full_block v lo hi p in
  let tail := aligned_ceil v lo <= p /\ aligned_floor v hi <= p in
  (prefix \/ body \/ tail) /\ ~ (prefix /\ body) /\ ~ (prefix /\ tail) /\ ~ (body /\ tail).
Proof.
  intros v lo hi p V. cbv zeta.
  rewrite (full_block_iff v lo hi p V). lia.
Qed.

(* Relative element columns vc and tc belong to two (possibly identical)
   rows. A vector begins at aligned vc, fits in its row, and the scalar tc
   lies in the trailing partial block. Intervals are half open in bytes. *)
Theorem vector_and_tail_disjoint : forall v bytes width pitch origin r t vc tc,
  0 < v -> 0 < bytes -> 0 < width -> width <= pitch ->
  0 <= vc -> vc+v <= width -> 0 <= tc < width ->
  (v | origin + r*pitch + vc) ->
  aligned_floor v (origin+t*pitch+width) <= origin+t*pitch+tc ->
  bytes*(origin+r*pitch+vc+v) <= bytes*(origin+t*pitch+tc) \/
  bytes*(origin+t*pitch+tc+1) <= bytes*(origin+r*pitch+vc).
Proof.
  intros v b w pitch s r t vc tc V B W P V0 V1 T aligned tail.
  destruct (Z.lt_trichotomy r t) as [lt | [eq | gt]].
  - left. apply Z.mul_le_mono_nonneg_l; nia.
  - subst t. left. apply Z.mul_le_mono_nonneg_l; [lia|].
    pose proof (greatest_aligned v (s+r*pitch+w) (s+r*pitch+vc+v)
      V (aligned_plus_width _ _ aligned) ltac:(lia)). lia.
  - right. apply Z.mul_le_mono_nonneg_l; nia.
Qed.

Print Assumptions exact_ownership.
Print Assumptions vector_and_tail_disjoint.

Definition covers (v lo hi p start : Z) :=
  (v | start) /\ lo <= start /\ start+v <= hi /\ start <= p < start+v.

Lemma covering_start_is_floor : forall v lo hi p start, 0 < v ->
  covers v lo hi p start -> start = aligned_floor v p.
Proof.
  intros v lo hi p start V [A [_ [_ [L R]]]].
  pose proof (greatest_aligned _ _ _ V A L) as H.
  destruct (Z.eq_dec start (aligned_floor v p)); [assumption|].
  pose proof (next_multiple _ _ _ V A (floor_aligned v p V) ltac:(lia)).
  pose proof (floor_bounds v p V). lia.
Qed.

Theorem scalar_body_iff_one_vector : forall v lo hi p, 0<v ->
  full_block v lo hi p <-> exists! start, covers v lo hi p start.
Proof.
  intros v lo hi p V. split.
  - intros [L R]. exists (aligned_floor v p). split.
    + unfold covers. pose proof (floor_bounds v p V).
      repeat split; try lia; apply floor_aligned; assumption.
    + intros y H. symmetry. eapply covering_start_is_floor; eassumption.
  - intros [x [H _]]. pose proof (covering_start_is_floor _ _ _ _ _ V H) as E.
    destruct H as [_ [L [R _]]]. unfold full_block. now rewrite <- E.
Qed.

Print Assumptions scalar_body_iff_one_vector.
