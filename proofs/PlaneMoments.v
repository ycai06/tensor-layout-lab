From Coq Require Import ZArith Bool List Lia Ring.
From LayoutLab Require Import Piecewise.
Import ListNotations.
Open Scope Z_scope.

Record point := Point { px:Z; py:Z; pz:Z; coefficient:Z }.
Fixpoint power (x:Z) (n:nat) := match n with O=>1 | S j=>x*power x j end.
Fixpoint residual (fs:list formula) s :=
  match fs with []=>1 | f::t=>(pz s-evaluate f (px s) (py s))*residual t s end.
Definition term a b c fs s :=
  coefficient s * power (px s) a * power (py s) b * power (pz s) c * residual fs s.
Fixpoint moment (ps:list point) a b c fs :=
  match ps with []=>0 | s::t=>term a b c fs s + moment t a b c fs end.

Lemma expand_product : forall ps a b c f fs,
  moment ps a b c (f::fs) =
  moment ps a b (S c) fs - constant f*moment ps a b c fs -
  row_stride f*moment ps (S a) b c fs - col_stride f*moment ps a (S b) c fs.
Proof.
  intro ps. induction ps as [|s ps IH]; intros; [cbn [moment]; ring|].
  cbn [moment]. rewrite IH. unfold term. cbn [residual power]. unfold evaluate. ring.
Qed.

Definition indices k := seq 0 (S k).
Definition low_check ps k := forallb (fun a => forallb (fun b => forallb (fun c =>
  if (Nat.leb (a+b+c) k && negb (Nat.eqb a 0 && Nat.eqb b 0 && Nat.eqb c k))%bool
  then Z.eqb (moment ps a b c []) 0 else true) (indices k)) (indices k)) (indices k).
Lemma index_in : forall a k, (a<=k)%nat -> In a (indices k).
Proof. intros. unfold indices. apply in_seq. lia. Qed.
Lemma low_base : forall ps k, low_check ps k=true -> forall a b c,
  (a+b+c<=k)%nat -> (0<a \/ 0<b \/ a+b+c<k)%nat -> moment ps a b c []=0.
Proof.
  intros ps k Valid a b c Bound Low. unfold low_check in Valid.
  rewrite forallb_forall in Valid. specialize (Valid a (index_in a k ltac:(lia))).
  rewrite forallb_forall in Valid. specialize (Valid b (index_in b k ltac:(lia))).
  rewrite forallb_forall in Valid. specialize (Valid c (index_in c k ltac:(lia))).
  assert (L:Nat.leb (a+b+c) k=true) by (apply Nat.leb_le; lia).
  assert (N:(Nat.eqb a 0 && Nat.eqb b 0 && Nat.eqb c k)%bool=false).
  { destruct (_ && _ && _)%bool eqn:E; [|reflexivity].
    repeat rewrite andb_true_iff in E. destruct E as [[A B] C].
    apply Nat.eqb_eq in A,B,C. lia. }
  rewrite L,N in Valid. now apply Z.eqb_eq.
Qed.

Lemma low_product : forall ps k, low_check ps k=true -> forall fs a b c,
  (a+b+c+length fs<=k)%nat -> (0<a \/ 0<b \/ a+b+c+length fs<k)%nat ->
  moment ps a b c fs=0.
Proof.
  intros ps k Valid fs. induction fs as [|f fs IH]; intros a b c Bound Low.
  - apply (low_base ps k Valid); cbn [length] in *; lia.
  - cbn [length] in *. rewrite expand_product.
    rewrite !IH by lia. ring.
Qed.

Lemma monic : forall ps k, low_check ps k=true -> forall fs c,
  (c+length fs=k)%nat -> moment ps 0 0 c fs=moment ps 0 0 k [].
Proof.
  intros ps k Valid fs. induction fs as [|f fs IH]; intros c Bound.
  - cbn [length] in Bound. assert (c=k) as -> by lia. reflexivity.
  - cbn [length] in Bound. rewrite expand_product. rewrite IH by lia.
    rewrite (low_product ps k Valid fs 0 0 c) by lia.
    rewrite (low_product ps k Valid fs 1 0 c) by lia.
    rewrite (low_product ps k Valid fs 0 1 c) by lia. ring.
Qed.

Lemma zero_factor : forall fs s, (exists f, In f fs /\ evaluate f (px s) (py s)=pz s) ->
  residual fs s=0.
Proof.
  intros fs s. induction fs as [|a fs IH]; intros [f [Hin E]]; [inversion Hin|].
  cbn [residual]. destruct Hin as [<-|Hin]; [rewrite E; ring|].
  assert (Z:residual fs s=0) by (apply IH; exists f; auto). rewrite Z. ring.
Qed.

Lemma covered_moment_zero : forall ps fs a b c,
  (forall s, In s ps -> exists f, In f fs /\ evaluate f (px s) (py s)=pz s) ->
  moment ps a b c fs=0.
Proof.
  intros ps fs a b c. induction ps as [|s ps IH]; intros Cover; [reflexivity|].
  cbn [moment]. unfold term. rewrite zero_factor by (apply Cover; now left).
  rewrite IH; [ring|]. intros. apply Cover; now right.
Qed.

Definition lies_on bits pitch h w s :=
  (0 <=? px s) && (px s <? h) && (0 <=? py s) && (py s <? w) &&
  (pz s =? swizzled bits pitch (px s) (py s)).
Theorem not_k_planes : forall k ps bits pitch h w fs,
  forallb (lies_on bits pitch h w) ps=true -> low_check ps k=true ->
  moment ps 0 0 k []<>0 -> pointwise_covers bits pitch h w fs -> (k<length fs)%nat.
Proof.
  intros k ps bits pitch h w fs Valid Low Top Cover.
  destruct (lt_dec k (length fs)); [assumption|].
  assert (D:(k-length fs+length fs=k)%nat) by lia.
  pose proof (monic ps k Low fs (k-length fs)%nat D) as M.
  rewrite covered_moment_zero in M.
  - exfalso. apply Top. symmetry. exact M.
  - intros s Hs. rewrite forallb_forall in Valid. specialize (Valid s Hs).
    unfold lies_on in Valid. repeat rewrite andb_true_iff in Valid.
    destruct Valid as [[[[X Hx] Y] Hy] E].
    apply Z.leb_le in X,Y. apply Z.ltb_lt in Hx,Hy. apply Z.eqb_eq in E.
    destruct (Cover (px s) (py s) ltac:(lia) ltac:(lia)) as [f [Hin Hit]].
    exists f. split; [assumption|lia].
Qed.

Print Assumptions not_k_planes.
