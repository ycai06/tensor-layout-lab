From Coq Require Import ZArith List Lia Ring.
From LayoutLab Require Import Dense.
Import ListNotations.
Open Scope Z_scope.

Record position := cell { frame : Z; component : Z; lane : Z; head : Z; channel : Z }.
Definition valid F P H D u :=
  0<=frame u<F /\ 0<=component u<2 /\ 0<=lane u<P /\ 0<=head u<H /\ 0<=channel u<D.

Definition extents (hnd combined:bool) (F P H D:Z) :=
  D :: (if hnd then [P;H] else [H;P]) ++ (if combined then [2;F] else [F]).
Definition digits (hnd combined:bool) u :=
  channel u :: (if hnd then [lane u;head u] else [head u;lane u]) ++
       (if combined then [component u;frame u] else [frame u]).
Definition bank (combined:bool) u := if combined then 0 else component u.
Definition physical hnd combined F P H D u :=
  (bank combined u, pack (extents hnd combined F P H D) (digits hnd combined u)).

Lemma valid_digits : forall mode combined F P H D u,
  valid F P H D u -> in_box (extents mode combined F P H D) (digits mode combined u).
Proof.
  intros mode combined F P H D u (Hf & Hkv & Hl & Hh & Hc).
  destruct mode, combined; cbn [extents digits app]; unfold in_box;
    repeat (apply Forall2_cons; [assumption|]); apply Forall2_nil.
Qed.

Theorem physical_injective : forall mode combined F P H D u v,
  valid F P H D u -> valid F P H D v ->
  physical mode combined F P H D u = physical mode combined F P H D v -> u=v.
Proof.
  intros mode combined F P H D u v Hu Hv Heq.
  pose proof (f_equal (@fst Z Z) Heq) as Hbank.
  pose proof (f_equal (@snd Z Z) Heq) as Haddr.
  change (bank combined u=bank combined v) in Hbank.
  change (pack (extents mode combined F P H D) (digits mode combined u) =
          pack (extents mode combined F P H D) (digits mode combined v)) in Haddr.
  apply (f_equal (unpack (extents mode combined F P H D))) in Haddr.
  rewrite (unpack_pack _ _ (valid_digits mode combined _ _ _ _ u Hu)),
          (unpack_pack _ _ (valid_digits mode combined _ _ _ _ v Hv)) in Haddr.
  destruct u,v,mode,combined; cbn [digits bank app channel head lane frame component] in *;
    injection Haddr; intros; subst; reflexivity.
Qed.

(* All heads, channels and both components are present for a whole-token
   access. Two such accesses share a scalar exactly when their slots agree. *)
Theorem whole_token_overlap : forall mode combined F P H D f1 l1 f2 l2,
  0<=f1<F -> 0<=f2<F -> 0<=l1<P -> 0<=l2<P -> 0<H -> 0<D ->
  (exists k1 h1 c1 k2 h2 c2,
    valid F P H D (cell f1 k1 l1 h1 c1) /\ valid F P H D (cell f2 k2 l2 h2 c2) /\
    physical mode combined F P H D (cell f1 k1 l1 h1 c1) =
    physical mode combined F P H D (cell f2 k2 l2 h2 c2))
  <-> f1=f2 /\ l1=l2.
Proof.
  intros. split.
  - intros (k & h & c & k' & h' & c' & Hv & Hw & He).
    apply (physical_injective _ _ _ _ _ _ _ _ Hv Hw) in He. inversion He. auto.
  - intros [-> ->]. exists 0,0,0,0,0,0. unfold valid. cbn. repeat split; lia.
Qed.

Definition clipped_lo P first start page := Z.max 0 (first+start-page*P).
Definition clipped_hi P first stop page := Z.min P (first+stop-page*P).

Lemma token_in_clipped_page : forall P first start stop page l,
  0<P -> (clipped_lo P first start page <= l < clipped_hi P first stop page <->
  exists t, start<=t<stop /\ (first+t)/P=page /\ (first+t) mod P=l).
Proof.
  intros P first start stop page l HP.
  unfold clipped_lo, clipped_hi. split.
  - intros H. exists (page*P+l-first).
    assert (0<=l<P) by lia. split; [lia|].
    replace (first+(page*P+l-first)) with (l+page*P) by ring.
    rewrite Z.div_add, Z.mod_add by lia. rewrite Z.div_small, Z.mod_small by lia. lia.
  - intros (t & Ht & Hpage & Hlane).
    pose proof (Z.div_mod (first+t) P ltac:(lia)).
    pose proof (Z.mod_pos_bound (first+t) P HP). rewrite Hpage, Hlane in *. lia.
Qed.

Theorem clipped_pages_intersect : forall P f s e j f' s' e' j',
  0<P ->
  (exists a b, s<=a<e /\ s'<=b<e' /\
    (f+a)/P=j /\ (f'+b)/P=j' /\ (f+a) mod P=(f'+b) mod P) <->
  Z.max (clipped_lo P f s j) (clipped_lo P f' s' j') <
  Z.min (clipped_hi P f e j) (clipped_hi P f' e' j').
Proof.
  intros P f s e j f' s' e' j' HP. split.
  - intros (a & b & Ha & Hb & Hj & Hj' & Hl).
    assert (H1:clipped_lo P f s j <= (f+a) mod P < clipped_hi P f e j).
    { apply token_in_clipped_page; [assumption|]. exists a; tauto. }
    assert (H2:clipped_lo P f' s' j' <= (f+a) mod P < clipped_hi P f' e' j').
    { apply token_in_clipped_page; [assumption|]. exists b; intuition. }
    lia.
  - intros H. set (l:=Z.max (clipped_lo P f s j) (clipped_lo P f' s' j')).
    assert (H1:clipped_lo P f s j<=l<clipped_hi P f e j) by (unfold l; lia).
    assert (H2:clipped_lo P f' s' j'<=l<clipped_hi P f' e' j') by (unfold l; lia).
    apply (token_in_clipped_page _ _ _ _ _ _ HP) in H1 as (a & Ha & Hj & Hl).
    apply (token_in_clipped_page _ _ _ _ _ _ HP) in H2 as (b & Hb & Hj' & Hl').
    exists a,b. intuition congruence.
Qed.

Print Assumptions physical_injective.
Print Assumptions whole_token_overlap.
Print Assumptions token_in_clipped_page.
Print Assumptions clipped_pages_intersect.
