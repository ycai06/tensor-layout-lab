From Coq Require Import ZArith Bool Lia Ring.

From LayoutLab Require Import Guarded.

Open Scope Z_scope.

Module Layout.



Theorem declared_domain_has_instance : exists p0 p1 : Z, ((1) <= p0 /\ ((1) <= p1 /\ True)).

Proof. exists (1), (1); repeat split; vm_compute; discriminate || reflexivity || congruence. Qed.

Section SelectedView.

Variables p0 p1 : Z.

Hypothesis domain0 : (1) <= p0.

Hypothesis domain1 : (1) <= p1.

Lemma view_well_formed : (0<p0 /\ (0<p1 /\ True)).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ True))).

Definition guard1 (v:(Z * (Z * unit)%type)%type) := (Z.leb (((fst v) + (-1)) mod (3)) ((fst (snd v)) mod (3))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * unit)%type)%type => (within p1 (fst v) /\ (within p0 (fst (snd v)) /\ True))).

Definition to2 := (fun v : (Z * (Z * unit)%type)%type => ((fst (snd v)),((fst v),tt))).

Definition inv2 := (fun v : (Z * (Z * unit)%type)%type => ((fst (snd v)),((fst v),tt))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>to2 x=y).

Definition back2 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>Some (inv2 y)).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. apply bijection_correct.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 box2 to2 inv2 fst snd]; intuition.
  - intros [u0 [u1 []]] _; reflexivity.
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (-1)+(((fst x)*p1)+((fst (snd x))*(2))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull2 y).

Theorem read_agrees_with_forward : forall y, box2 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards2 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct2. Qed.

Definition observable := ((p0,(p1,tt)),((p1,(p0,tt)),read_element)).

Definition domain_box := ((p0,(p1,tt)), box2).

End SelectedView.


End Layout.


Ltac simplify_guards :=
  repeat match goal with
  | H: andb _ _ = true |- _ => apply andb_true_iff in H; destruct H
  | H: (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H: (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H: (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H: (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H: (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H: (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H: _ /\ _ |- _ => destruct H
  end.
Ltac split_read_guards :=
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b eqn:?; cbn beta iota zeta
  end.
Ltac reduce_digits :=
  repeat first [progress rewrite Z.div_small by lia |
                progress rewrite Z.mod_small by lia |
                progress rewrite xor_same by lia |
                progress rewrite xor_involution].


Lemma bounded_some_inj (x y:Z) : Some x=Some y -> x=y. Proof. congruence. Qed.

Section Capacity.

Variables p0 p1 : Z.

Hypothesis bound0 : (1)<=p0.

Hypothesis bound1 : (1)<=p1.

Theorem live_bounds : 0<=((p0 * p1) + ((2) * p1)) /\ forall y addr, (snd (Layout.domain_box p0 p1)) y -> (snd (snd (Layout.observable p0 p1))) y=Some addr -> 0<=addr<((p0 * p1) + ((2) * p1)).

Proof. split.

 - simplify_guards; nia.

 - intros [u0 [u1 []]] addr Hb Hr. cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within Layout.box0 Layout.forwards0 Layout.pull0 Layout.box1 Layout.guard1 Layout.step1 Layout.back1 Layout.forwards1 Layout.pull1 Layout.box2 Layout.to2 Layout.inv2 Layout.step2 Layout.back2 Layout.forwards2 Layout.pull2 Layout.root_element Layout.read_element Layout.observable Layout.domain_box] in Hb,Hr |- *. simplify_guards.

   repeat match type of Hr with context [if ?g then _ else _] => destruct g eqn:?; cbn beta iota zeta in Hr; try discriminate end.

   all: try discriminate; simplify_guards; apply bounded_some_inj in Hr; subst addr; reduce_digits.

   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg u0 p0 ltac:(lia) ltac:(lia)) as H).

   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg (p1-1-u0) p0 ltac:(lia) ltac:(lia)) as H).

   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg u0 p1 ltac:(lia) ltac:(lia)) as H).

   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg (p1-1-u0) p1 ltac:(lia) ltac:(lia)) as H).

   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg u1 p0 ltac:(lia) ltac:(lia)) as H).

   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg (p0-1-u1) p0 ltac:(lia) ltac:(lia)) as H).

   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg u1 p1 ltac:(lia) ltac:(lia)) as H).

   all: try (let H:=fresh in pose proof (Z.mul_nonneg_nonneg (p0-1-u1) p1 ltac:(lia) ltac:(lia)) as H).

   all: try nia.

   all: destruct (Z.eq_dec u0 0); [subst u0|]; try nia.

   all: destruct (Z.eq_dec u1 0); [subst u1|]; try nia.

   all: repeat match goal with H : context [?a mod ?m] |- _ => let r:=eval vm_compute in (a mod m) in lazymatch r with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; progress change (a mod m) with r in H end;

     lia. Qed.

End Capacity.

Print Assumptions live_bounds.
