From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.

(* Axes are listed from fastest to slowest in the requested logical traversal. *)
Definition axis := (Z*Z)%type.
Definition term := (Z*Z)%type.
Fixpoint volume (dims:list Z) := match dims with []=>1 | d::ds=>d*volume ds end.
Fixpoint flat (axes:list axis) (i:Z) := match axes with
| []=>0 | (d,s)::rest=>s*(i mod d)+flat rest (i/d) end.
Fixpoint evaluate (terms:list term) (i:Z) := match terms with
| []=>0 | (p,w)::rest=>w*(i/p)+evaluate rest i end.
Definition impulse p w q := if p=?q then w else 0.
Fixpoint coefficient (terms:list term) (q:Z) := match terms with
| []=>0 | (p,w)::rest=>impulse p w q+coefficient rest q end.
Definition positive (terms:list term) := Forall (fun pw=>0<fst pw) terms.
Fixpoint series (n:nat) (weights:Z->Z) (i:Z) :=
  match n with O=>0 | S k=>let q:=Z.of_nat (S k) in series k weights i+weights q*(i/q) end.

Lemma series_plus : forall n a b i,
  series n (fun q=>a q+b q) i=series n a i+series n b i.
Proof. induction n; intros; cbn [series]; [ring|rewrite IHn; ring]. Qed.
Lemma series_ext : forall n a b i,
  (forall q, 1<=q<=Z.of_nat n -> a q=b q) -> series n a i=series n b i.
Proof.
  induction n; intros a b i H; cbn [series]; [reflexivity|].
  rewrite (IHn a b i) by (intros; apply H; lia).
  rewrite H by lia. reflexivity.
Qed.
Lemma series_zero : forall n i, series n (fun _=>0) i=0.
Proof. induction n; intro; cbn [series]; [reflexivity|rewrite IHn; ring]. Qed.
Lemma series_impulse : forall n p w i, 0<p ->
  series n (impulse p w) i=if p<=?Z.of_nat n then w*(i/p) else 0.
Proof.
  induction n; intros p w i Hp; cbn [series].
  - destruct (Z.leb_spec p (Z.of_nat O)); [lia|reflexivity].
  - rewrite IHn by lia.
    unfold impulse. destruct (Z.leb_spec p (Z.of_nat n)),
      (Z.eqb_spec p (Z.of_nat (S n))), (Z.leb_spec p (Z.of_nat (S n))); try lia; try subst p; ring.
Qed.
Lemma evaluate_as_series : forall terms, positive terms -> forall n i, 0<=i<=Z.of_nat n ->
   evaluate terms i=series n (coefficient terms) i.
Proof.
  induction terms as [|[p w] rest IH]; intros Good n i Hi.
  - cbn [evaluate]. change (0=series n (fun _=>0) i). symmetry; apply series_zero.
  - inversion Good as [|? ? Hp Hrest]; subst. cbn [fst] in Hp.
    cbn [evaluate]. change (w*(i/p)+evaluate rest i =
      series n (fun q=>impulse p w q+coefficient rest q) i).
    rewrite series_plus, series_impulse by lia. rewrite (IH Hrest n i Hi).
    destruct (Z.leb_spec p (Z.of_nat n)); [ring|rewrite Z.div_small by lia; ring].
Qed.

Theorem unique_floor_coefficients : forall a b size, positive a -> positive b ->
  (forall i,0<=i<size -> evaluate a i=evaluate b i) <->
  (forall q,1<=q<size -> coefficient a q=coefficient b q).
Proof.
  intros a b sz Ha Hb. split.
  - intro E.
    assert (IH:forall n, Z.of_nat n<sz -> forall q,1<=q<=Z.of_nat n -> coefficient a q=coefficient b q).
    { induction n as [|n IH]; intros Hsz q Hq; [lia|].
      destruct (Z_le_gt_dec q (Z.of_nat n)) as [Old|New]; [apply IH; lia|].
      assert (Eq:q=Z.of_nat (S n)) by lia. subst q.
      pose proof (E (Z.of_nat (S n)) ltac:(lia)) as Q.
      rewrite (evaluate_as_series a Ha (S n)),(evaluate_as_series b Hb (S n)) in Q by lia.
      cbn [series] in Q. rewrite Z.div_same in Q by lia.
      rewrite (series_ext n (coefficient a) (coefficient b)) in Q by (apply IH; lia). lia. }
    intros q Hq. apply (IH (Z.to_nat q)); rewrite Z2Nat.id by lia; lia.
  - intros H i Hi. rewrite (evaluate_as_series a Ha (Z.to_nat i)),(evaluate_as_series b Hb (Z.to_nat i))
      by (rewrite Z2Nat.id by lia; lia).
    apply series_ext. intros q Hq; rewrite Z2Nat.id in Hq by lia. apply H; lia.
Qed.

Fixpoint raw (p:Z) (axes:list axis) : list term := match axes with
| []=>[] | (d,s)::rest=>(p,s)::(p*d,-d*s)::raw (p*d) rest end.

Fixpoint boundaries p carry (axes:list axis) : list term := match axes with
| []=>[] | (d,s)::rest=>if d=?1 then boundaries p carry rest
                         else (p,s-carry)::boundaries (p*d) (d*s) rest end.

Lemma raw_exact : forall axes, positive axes -> forall p i, 0<p ->
  flat axes (i/p)=evaluate (raw p axes) i.
Proof.
  induction axes as [|[d s] rest IH]; intros H p i Hp; [reflexivity|].
  inversion H as [|? ? Hd Hr]; subst; cbn [fst] in Hd.
  cbn [flat raw evaluate]. rewrite Z.div_div by lia. rewrite (IH Hr (p*d) i) by nia.
  pose proof (Z.div_mod (i/p) d ltac:(lia)). rewrite Z.div_div in H0 by lia. nia.
Qed.

Lemma boundaries_exact : forall axes, positive axes -> forall p carry i,
  0<p -> 0<=i<p*volume (map fst axes) ->
  flat axes (i/p)=carry*(i/p)+evaluate (boundaries p carry axes) i.
Proof.
  induction axes as [|[d s] rest IH]; intros Good p carry i Hp Hi.
  - cbn [map volume] in Hi. cbn [flat boundaries evaluate]. rewrite Z.div_small by lia; ring.
  - inversion Good as [|? ? Hd Hr]; subst; cbn [fst] in Hd.
    cbn [map fst volume] in Hi. cbn [flat boundaries].
    destruct (Z.eqb_spec d 1) as [->|Hnot].
    + rewrite Z.mod_1_r,Z.div_1_r. rewrite (IH Hr p carry i) by nia. ring.
    + cbn [evaluate]. rewrite Z.div_div by lia. rewrite (IH Hr (p*d) (d*s) i) by nia.
      pose proof (Z.div_mod (i/p) d ltac:(lia)) as Eq. rewrite Z.div_div in Eq by lia. nia.
Qed.

Lemma periods_positive : forall axes, positive axes -> forall p carry, 0<p ->
  positive (boundaries p carry axes) /\ positive (raw p axes).
Proof.
  induction axes as [|[d s] rest IH]; intros Good p c Hp; [split; constructor|].
  inversion Good as [|? ? Hd Hr]; subst; cbn [fst] in Hd.
  pose proof (IH Hr p c Hp) as [Unit _].
  pose proof (IH Hr (p*d) (d*s) ltac:(nia)) as [Next Raw].
  cbn [boundaries raw]. split.
  - destruct (d=?1); [exact Unit|constructor; [exact Hp|exact Next]].
  - constructor; [exact Hp|constructor; [cbn [fst]; nia|exact Raw]].
Qed.

Fixpoint periods p (dims:list Z) := match dims with
| []=>[] | d::ds=>if d=?1 then periods p ds else p::periods (p*d) ds end.
Definition pos_dims := Forall (fun d:Z=>0<d).
Lemma axes_positive : forall axes, pos_dims (map fst axes) -> positive axes.
Proof. intros axes H. unfold pos_dims in H; unfold positive. rewrite Forall_forall in *. intros x Hx; apply H,in_map; assumption. Qed.

Lemma periods_distinct : forall dims, pos_dims dims -> forall p, 0<p ->
  NoDup (periods p dims) /\ forall q, In q (periods p dims) -> p<=q.
Proof.
  induction dims as [|d ds IH]; intros H p Hp; [split; [constructor|contradiction]|].
  inversion H as [|? ? Hd Hds]; subst. cbn [periods].
  destruct (Z.eqb_spec d 1); [apply IH; assumption|].
  destruct (IH Hds (p*d) ltac:(nia)) as [Unique Least].
  split.
  - constructor; [intro At; specialize (Least p At); nia|exact Unique].
  - intros q [Eq|InTail]; [lia|specialize (Least q InTail); nia].
Qed.

Fixpoint synth p carry (dims:list Z) (weights:Z->Z) : list axis := match dims with
| []=>[] | d::ds=>if d=?1 then (d,0)::synth p carry ds weights
                   else let s:=carry+weights p in (d,s)::synth (p*d) (d*s) ds weights end.
Lemma synth_shape : forall dims p c f, map fst (synth p c dims f)=dims.
Proof. induction dims; intros; [reflexivity|cbn [synth]; destruct (a=?1); cbn [map fst]; now rewrite IHdims]. Qed.
Lemma synth_basis : forall dims p c f,
  boundaries p c (synth p c dims f)=map (fun q=>(q,f q)) (periods p dims).
Proof.
  induction dims as [|d ds IH]; intros p c f; [reflexivity|].
  cbn [synth periods]. destruct (d=?1) eqn:E; cbn [boundaries map]; rewrite E.
  - apply IH.
  - replace (c+f p-c) with (f p) by ring. now rewrite IH.
Qed.
Lemma boundary_keys : forall axes p c, map fst (boundaries p c axes)=periods p (map fst axes).
Proof.
  induction axes as [|[d s] rest IH]; intros; [reflexivity|].
  cbn [map fst periods boundaries]. destruct (d=?1); [apply IH|cbn [map fst]; now rewrite IH].
Qed.
Lemma coefficient_outside : forall terms q, ~In q (map fst terms) -> coefficient terms q=0.
Proof.
  induction terms as [|[p w] rest IH]; intros; [reflexivity|].
  cbn [map fst In] in H. cbn [coefficient]. unfold impulse.
  destruct (Z.eqb_spec p q); [tauto|rewrite IH by tauto; ring].
Qed.
Lemma map_coefficient : forall ps, NoDup ps -> forall f q,
  coefficient (map (fun p=>(p,f p)) ps) q=if in_dec Z.eq_dec q ps then f q else 0.
Proof.
  induction ps as [|p ps IH]; intros H f q; [reflexivity|].
  inversion H as [|? ? Hnot Htail]; subst. cbn [map coefficient]. unfold impulse.
  rewrite (IH Htail f q).
  destruct (in_dec Z.eq_dec q (p::ps)), (in_dec Z.eq_dec q ps), (Z.eqb_spec p q);
    subst; cbn [In] in *; try tauto; try congruence; ring.
Qed.

Lemma flat_raw : forall axes, positive axes -> forall i, flat axes i=evaluate (raw 1 axes) i.
Proof. intros a H i. pose proof (raw_exact a H 1 i ltac:(lia)). now rewrite Z.div_1_r in H0. Qed.
Lemma flat_boundary : forall a, positive a -> forall i, 0<=i<volume (map fst a) ->
   flat a i=evaluate (boundaries 1 0 a) i.
Proof. intros a H i Hi. pose proof (boundaries_exact a H 1 0 i ltac:(lia) ltac:(lia)).
  rewrite Z.div_1_r in H0. lia.
Qed.

Theorem reshape_iff : forall source dims, positive source -> pos_dims dims ->
  volume (map fst source)=volume dims ->
  (exists target, map fst target=dims /\
    forall i, 0<=i<volume dims -> flat source i=flat target i) <->
  (forall q, 1<=q<volume dims -> coefficient (raw 1 source) q<>0 -> In q (periods 1 dims)).
Proof.
  intros src dims Hs Hd Size. set (ts:=raw 1 src).
  assert (RawPos:positive ts) by (apply (proj2 (periods_positive src Hs 1 0 ltac:(lia)))).
  split.
  - intros [tgt [Shape Equal]] q Hq Coeff.
    assert (Ht:positive tgt) by (apply axes_positive; rewrite Shape; exact Hd).
    set (tt:=boundaries 1 0 tgt).
    assert (Tpos:positive tt) by (apply (proj1 (periods_positive tgt Ht 1 0 ltac:(lia)))).
    assert (Match:forall i, 0<=i<volume dims -> evaluate ts i=evaluate tt i).
    { intros i Hi. unfold ts,tt. rewrite <-flat_raw by assumption.
      rewrite <-flat_boundary by (try assumption; rewrite Shape; exact Hi). apply Equal; assumption. }
    pose proof (proj1 (unique_floor_coefficients ts tt (volume dims) RawPos Tpos) Match q Hq) as E.
    destruct (in_dec Z.eq_dec q (periods 1 dims)) as [Y|N]; [exact Y|].
    assert (coefficient tt q=0).
    { apply coefficient_outside. unfold tt. rewrite boundary_keys,Shape. exact N. }
    fold ts in Coeff. congruence.
  - intros Support. set (f:=coefficient ts). set (tgt:=synth 1 0 dims f).
    assert (Shape:map fst tgt=dims) by apply synth_shape.
    assert (Ht:positive tgt) by (apply axes_positive; rewrite Shape; exact Hd).
    set (tt:=boundaries 1 0 tgt).
    assert (Tpos:positive tt) by (apply (proj1 (periods_positive tgt Ht 1 0 ltac:(lia)))).
    assert (Match:forall q, 1<=q<volume dims -> coefficient ts q=coefficient tt q).
    { intros q Hq. unfold tt,tgt. rewrite synth_basis, map_coefficient by
        (apply (proj1 (periods_distinct dims Hd 1 ltac:(lia)))).
      destruct (in_dec Z.eq_dec q (periods 1 dims)); [reflexivity|].
      destruct (Z.eq_dec (coefficient ts q) 0); [assumption|].
      exfalso; apply n, Support; assumption. }
    exists tgt; split; [exact Shape|]. intros i Hi. rewrite flat_raw by assumption.
    rewrite (flat_boundary tgt Ht) by (rewrite Shape; assumption).
    apply (proj2 (unique_floor_coefficients ts tt (volume dims) RawPos Tpos) Match); assumption.
Qed.

Theorem empty_has_view : forall src dims, volume dims=0 ->
  exists target, map fst target=dims /\ forall i,0<=i<volume dims -> flat src i=flat target i.
Proof. intros src ds E. exists (synth 1 0 ds (fun _=>0)). split; [apply synth_shape|intros; lia]. Qed.
Print Assumptions unique_floor_coefficients.
Print Assumptions reshape_iff.
Print Assumptions empty_has_view.
