From Coq Require Import ZArith Bool Lia Ring.

From LayoutLab Require Import Guarded.

Open Scope Z_scope.

Module Layout.



Theorem declared_domain_has_instance : exists p0 : Z, ((1) <= p0 /\ True).

Proof. exists (1); repeat split; vm_compute; discriminate || reflexivity || congruence. Qed.

Section SelectedView.

Variables p0 : Z.

Hypothesis domain0 : (1) <= p0.

Lemma view_well_formed : (0<p0 /\ (0<(2) /\ (0<(p0*(2)) /\ True))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within (p0*(2)) (fst v) /\ True)).

Definition separate1 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition restore1 := (fun v : (unit * (Z*Z)%type)%type => ((fst (snd v)),((snd (snd v)),tt))).

Definition destination1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * unit)%type -> Prop := (axis_forward separate1 destination1 (merged (2))).

Definition back1 : (Z * unit)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore1 destination1 (split_index (2))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(both (within p0) (within (2)))) (ty:=(within (p0*(2)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[] [a b]]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within (p0*(2)) (fst v) /\ True)).

Definition guard2 (v:(Z * unit)%type) := (Z.eqb ((fst v) mod (2)) (0)).

Definition step2 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>x=y /\ guard2 x=true).

Definition back2 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>if guard2 y then Some y else None).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. apply mask_correct.
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (0)+(((fst x)*(1))+((fst (snd x))*(0))).

Definition read_element (y:(Z * unit)%type) := map_option root_element (pull2 y).

Theorem read_agrees_with_forward : forall y, box2 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards2 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct2. Qed.

Definition observable := ((p0,tt),(((p0*(2)),tt),read_element)).

Definition domain_box := ((p0,tt), box2).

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


Lemma live_address_inj (x y : Z) : Some x = Some y -> x=y. Proof. congruence. Qed.

Definition agrees (c0 c1:Z) : Prop := forall p0 : Z, ((1)<=p0 /\ True) -> forall y addr, (snd (Layout.domain_box p0)) y -> (snd (snd (Layout.observable p0))) y=Some addr -> ((((1)*(1))*c0)+(((1)*(fst y))*c1))=addr.

Theorem no_integer_formula : forall c0 c1 : Z, agrees c0 c1 -> False.

Proof. intros c0 c1 All. unfold agrees in All.

  pose proof (All (1) ltac:(repeat split; nia) ((0),tt) (0) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row0.

  assert (Linear0: (((1)*c0))=(0)). { etransitivity; [|exact Row0]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All (2) ltac:(repeat split; nia) ((2),tt) (1) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row1.

  assert (Linear1: (((1)*c0)+((2)*c1))=(1)). { etransitivity; [|exact Row1]; cbv beta iota zeta delta [fst snd]; ring. }

  repeat split; lia. Qed.

Print Assumptions no_integer_formula.
