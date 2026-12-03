From Coq Require Import ZArith Bool List Lia Ring.
From LayoutLab Require Import Piecewise.
Import ListNotations.
Open Scope Z_scope.

Record observation := Obs { sx:Z; sy:Z; sa:Z; mass:nat }.
Definition hit m f s := Z.eqb (evaluate f (sx s) (sy s) mod m) (sa s mod m).
Definition vote m f s := if hit m f s then mass s else 0%nat.
Fixpoint weight m f ps := match ps with
  | []=>0%nat | s::tl=>(vote m f s+weight m f tl)%nat end.
Fixpoint total ps := match ps with []=>0%nat | s::tl=>(mass s + total tl)%nat end.
Fixpoint credits m fs ps := match fs with
  | []=>0%nat | f::tl=>(weight m f ps+credits m tl ps)%nat end.
Fixpoint at_point m fs s := match fs with
  | []=>0%nat | f::tl=>(vote m f s+at_point m tl s)%nat end.

Lemma credits_cons : forall m fs s ps,
  credits m fs (s::ps)=(at_point m fs s+credits m fs ps)%nat.
Proof. intros m fs. induction fs; intros; simpl; [reflexivity|rewrite IHfs; lia]. Qed.

Lemma paid : forall m fs s, (exists f, In f fs /\ hit m f s=true) ->
  (mass s<=at_point m fs s)%nat.
Proof.
  intros m fs. induction fs as [|a fs IH]; intros s [f [Hin Eq]].
  - inversion Hin.
  - destruct Hin as [<-|Hin]; simpl.
    + unfold vote. rewrite Eq. lia.
    + assert (H:(mass s<=at_point m fs s)%nat) by (apply IH; exists f; auto). lia.
Qed.

Lemma conserved : forall m fs ps,
  (forall s, In s ps -> exists f, In f fs /\ hit m f s=true) ->
  (total ps<=credits m fs ps)%nat.
Proof.
  intros m fs ps. induction ps as [|s ps IH]; intros All; [simpl; lia|].
  rewrite credits_cons. cbn [total]. pose proof (paid m fs s (All s (or_introl eq_refl))).
  assert (T:(total ps<=credits m fs ps)%nat) by (apply IH; intros; apply All; now right).
  lia.
Qed.

Definition normalize m f := Formula (constant f mod m) (row_stride f mod m) (col_stride f mod m).
Lemma normalized_address : forall m f x y, 0<m ->
  evaluate (normalize m f) x y mod m=evaluate f x y mod m.
Proof.
  intros m [d u v] x y Hm.
  set (f:=Formula d u v).
  replace (evaluate f x y) with
    (evaluate (normalize m f) x y+(d/m+(u/m)*x+(v/m)*y)*m).
  - now rewrite Z.mod_add by lia.
  - unfold f,normalize,evaluate. cbn [constant row_stride col_stride].
    rewrite !Z.mod_eq by lia. ring.
Qed.

Lemma normalized_weight : forall m f ps, 0<m -> weight m (normalize m f) ps=weight m f ps.
Proof.
  intros m f ps Hm. induction ps as [|s ps IH]; [reflexivity|].
  cbn [weight]. unfold vote,hit. rewrite normalized_address,IH by assumption. reflexivity.
Qed.

Definition digits m := map Z.of_nat (seq 0 (Z.to_nat m)).
Definition planes m := flat_map (fun d => flat_map (fun u =>
  map (fun v => Formula d u v) (digits m)) (digits m)) (digits m).
Lemma digit : forall z m, 0<m -> In (z mod m) (digits m).
Proof.
  intros z m Hm. pose proof (Z.mod_pos_bound z m Hm). unfold digits.
  apply in_map_iff. exists (Z.to_nat (z mod m)). split; [lia|apply in_seq; lia].
Qed.
Lemma listed : forall m f, 0<m -> In (normalize m f) (planes m).
Proof.
  intros m [d u v] H. unfold planes,normalize. cbn [constant row_stride col_stride].
  apply in_flat_map. exists (d mod m). split; [now apply digit|].
  apply in_flat_map. exists (u mod m). split; [now apply digit|].
  apply in_map_iff. exists (v mod m). split; [reflexivity|now apply digit].
Qed.

Definition cap_ok m cap ps := forallb (fun f => Nat.leb (weight m f ps) cap) (planes m).
Lemma credit_limit : forall m cap fs ps, 0<m -> cap_ok m cap ps=true ->
  (credits m fs ps<=length fs*cap)%nat.
Proof.
  intros m cap fs ps Hm All. unfold cap_ok in All. rewrite forallb_forall in All.
  induction fs as [|f fs IH]; cbn [credits length]; [lia|].
  pose proof (All _ (listed m f Hm)) as M. apply Nat.leb_le in M.
  rewrite normalized_weight in M by assumption. lia.
Qed.

Definition valid bits pitch h w s :=
  (0 <=? sx s) && (sx s <? h) && (0 <=? sy s) && (sy s <? w) &&
  (sa s =? swizzled bits pitch (sx s) (sy s)).
Theorem packing_lower : forall m cap ps bits pitch h w fs, 0<m ->
  forallb (valid bits pitch h w) ps=true -> cap_ok m cap ps=true ->
  pointwise_covers bits pitch h w fs -> (total ps<=length fs*cap)%nat.
Proof.
  intros m cap ps bits pitch h w fs Hm Valid Cap Fit.
  apply Nat.le_trans with (credits m fs ps); [|now apply credit_limit].
  apply conserved. intros s Hin. rewrite forallb_forall in Valid.
  specialize (Valid s Hin). unfold valid in Valid.
  repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[X Hx] Y] Hy] E].
  apply Z.leb_le in X,Y. apply Z.ltb_lt in Hx,Hy. apply Z.eqb_eq in E.
  destruct (Fit (sx s) (sy s) ltac:(lia) ltac:(lia)) as [f [Inside Agree]].
  exists f. split; [assumption|]. unfold hit. rewrite Agree,E. apply Z.eqb_refl.
Qed.

Definition pitch_change old new f := Formula (constant f) (row_stride f+new-old) (col_stride f).
Lemma restrict_and_change_pitch : forall bits old new H W h w fs,
  h<=H -> w<=W -> pointwise_covers bits old H W fs ->
  pointwise_covers bits new h w (map (pitch_change old new) fs).
Proof.
  intros bits old new H W h w fs Hh Hw Cover x y Hx Hy.
  destruct (Cover x y ltac:(lia) ltac:(lia)) as [f [Hin E]].
  exists (pitch_change old new f). split; [now apply in_map|].
  unfold pitch_change,evaluate,swizzled in *. cbn [constant row_stride col_stride]. nia.
Qed.

Print Assumptions packing_lower.
Print Assumptions restrict_and_change_pitch.
