From Coq Require Import ZArith Bool List Lia.
From LayoutLab Require Import Piecewise PlanePacking.
Import ListNotations.
Open Scope Z_scope.

Record packing := Packing { limit:nat; measurements:list observation }.
Definition accurate bits pitch h w m p :=
  forallb (valid bits pitch h w) (measurements p) && cap_ok m (limit p) (measurements p).
Definition cuts m (k:nat) (f:formula) p :=
  Nat.ltb (weight m f (measurements p)+k*limit p) (total (measurements p)).
Definition origin_table m (k:nat) ps := forallb (fun u => forallb (fun v =>
  existsb (cuts m k (Formula 0 u v)) ps) (digits m)) (digits m).

Lemma subtract_one : forall m f front back data,
  credits m (front++f::back) data=(weight m f data+credits m (front++back) data)%nat.
Proof. intros m f front. induction front; intros; simpl; [reflexivity|rewrite IHfront; lia]. Qed.

Lemma paid_for_valid : forall bits pitch h w m ps fs,
  forallb (valid bits pitch h w) ps=true -> pointwise_covers bits pitch h w fs ->
  (total ps<=credits m fs ps)%nat.
Proof.
  intros bits pitch h w m ps fs Valid Cover. apply conserved.
  intros s Hin. rewrite forallb_forall in Valid. specialize (Valid _ Hin).
  unfold valid in Valid. repeat rewrite andb_true_iff in Valid.
  destruct Valid as [[[[X Hx] Y] Hy] E]. apply Z.leb_le in X,Y. apply Z.ltb_lt in Hx,Hy.
  destruct (Cover (sx s) (sy s) ltac:(lia) ltac:(lia)) as [f [HinF D]].
  exists f. split; [assumption|]. apply Z.eqb_eq in E. unfold hit.
  rewrite D,E. apply Z.eqb_refl.
Qed.

Theorem condition_on_origin : forall bits pitch h w m k ps fs,
  0<h -> 0<w -> 0<m -> swizzled bits pitch 0 0=0 ->
  forallb (accurate bits pitch h w m) ps=true ->
  origin_table m k ps=true -> pointwise_covers bits pitch h w fs ->
  (S (S k)<=length fs)%nat.
Proof.
  intros bits pitch h w m k ps fs Hh Hw Hm Origin Checks Table Cover.
  destruct (Cover 0 0 ltac:(lia) ltac:(lia)) as [f [Member Correct]].
  rewrite Origin in Correct. unfold evaluate in Correct.
  assert (D:constant f=0) by lia.
  set (u:=row_stride f mod m). set (v:=col_stride f mod m).
  unfold origin_table in Table. rewrite forallb_forall in Table.
  specialize (Table u (digit _ _ Hm)). rewrite forallb_forall in Table.
  specialize (Table v (digit _ _ Hm)). apply existsb_exists in Table as [p [Listed Cut]].
  rewrite forallb_forall in Checks. specialize (Checks p Listed). unfold accurate in Checks.
  apply andb_true_iff in Checks as [Valid Cap].
  unfold cuts in Cut. apply Nat.ltb_lt in Cut.
  assert (N:normalize m f=Formula 0 u v).
  { unfold normalize,u,v. now rewrite D,Z.mod_0_l by lia. }
  rewrite <- N, normalized_weight in Cut by assumption.
  pose proof (paid_for_valid _ _ _ _ m _ _ Valid Cover) as AllPaid.
  destruct (in_split _ _ Member) as [front [back Parts]]. rewrite Parts in AllPaid |- *.
  rewrite subtract_one in AllPaid.
  pose proof (credit_limit m (limit p) (front++back) (measurements p) Hm Cap) as Limit.
  destruct (le_dec (length (front++back)) k) as [Short|Long].
  - apply (Nat.mul_le_mono_r _ _ (limit p)) in Short. lia.
  - rewrite length_app in *. cbn [length]. lia.
Qed.

Print Assumptions condition_on_origin.

Definition grid_ok bits pitch h w fs := forallb (fun x => forallb (fun y =>
  existsb (fun f=>Z.eqb (evaluate f x y) (swizzled bits pitch x y)) fs) (digits w)) (digits h).
Lemma grid_covers : forall bits pitch h w fs,
  grid_ok bits pitch h w fs=true -> pointwise_covers bits pitch h w fs.
Proof.
  intros bits pitch h w fs Grid x y Hx Hy. unfold grid_ok in Grid.
  rewrite forallb_forall in Grid. pose proof (digit x h ltac:(lia)) as X.
  rewrite Z.mod_small in X by assumption. specialize (Grid x X).
  rewrite forallb_forall in Grid. pose proof (digit y w ltac:(lia)) as Y.
  rewrite Z.mod_small in Y by assumption. specialize (Grid y Y).
  apply existsb_exists in Grid as [f [Hin E]]. exists f. split; [assumption|now apply Z.eqb_eq].
Qed.
