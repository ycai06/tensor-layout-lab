From Coq Require Import ZArith Bool Lia Ring.

From LayoutLab Require Import Guarded.

Open Scope Z_scope.

Module Layout.



Section SelectedView.

Lemma view_well_formed : (0<(3) /\ (0<(2) /\ (0<((3)*(2)) /\ True))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within ((3)*(2)) (fst v) /\ True)).

Definition separate1 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition restore1 := (fun v : (unit * (Z*Z)%type)%type => ((fst (snd v)),((snd (snd v)),tt))).

Definition destination1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * unit)%type -> Prop := (axis_forward separate1 destination1 (merged (2))).

Definition back1 : (Z * unit)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore1 destination1 (split_index (2))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(both (within (3)) (within (2)))) (ty:=(within ((3)*(2)))).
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

Definition root_element (x:(Z * (Z * unit)%type)%type) := (0)+(((fst x)*(1))+((fst (snd x))*(0))).

Definition read_element (y:(Z * unit)%type) := map_option root_element (pull1 y).

Theorem read_agrees_with_forward : forall y, box1 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards1 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct1. Qed.

Definition observable := (tt,((((3)*(2)),tt),read_element)).

Definition domain_box := (tt, box1).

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

Definition agrees (c0 c1:Z) : Prop := True -> forall y addr, (snd (Layout.domain_box )) y -> (snd (snd (Layout.observable ))) y=Some addr -> ((((1)*(1))*c0)+(((1)*(fst y))*c1))=addr.

Theorem no_integer_formula : forall c0 c1 : Z, agrees c0 c1 -> False.

Proof. intros c0 c1 All. unfold agrees in All.

  pose proof (All  ltac:(repeat split; nia) ((0),tt) (0) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row0.

  assert (Linear0: (((1)*c0))=(0)). { etransitivity; [|exact Row0]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All  ltac:(repeat split; nia) ((1),tt) (0) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row1.

  assert (Linear1: (((1)*c0)+((1)*c1))=(0)). { etransitivity; [|exact Row1]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All  ltac:(repeat split; nia) ((2),tt) (1) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row2.

  assert (Linear2: (((1)*c0)+((2)*c1))=(1)). { etransitivity; [|exact Row2]; cbv beta iota zeta delta [fst snd]; ring. }

  repeat split; lia. Qed.

Print Assumptions no_integer_formula.
