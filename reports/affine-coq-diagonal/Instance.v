From Coq Require Import ZArith Bool Lia Ring.

From LayoutLab Require Import Guarded.

Open Scope Z_scope.

Module Layout.



Theorem declared_domain_has_instance : exists p0 : Z, ((1) <= p0 /\ True).

Proof. exists (1); repeat split; vm_compute; discriminate || reflexivity || congruence. Qed.

Section SelectedView.

Variables p0 : Z.

Hypothesis domain0 : (1) <= p0.

Lemma view_well_formed : (0<p0 /\ True).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within p0 (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within p0 (fst (snd v)) /\ True))).

Definition guard1 (v:(Z * (Z * unit)%type)%type) := (Z.eqb (fst v) (fst (snd v))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (0)+((fst x)*p0+(fst (snd x))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull1 y).

Theorem read_agrees_with_forward : forall y, box1 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards1 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct1. Qed.

Definition observable := ((p0,tt),((p0,(p0,tt)),read_element)).

Definition domain_box := ((p0,tt), box1).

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

Definition agrees (c0 c1 c2 c3 c4:Z) : Prop := forall p0 : Z, ((1)<=p0 /\ True) -> forall y addr, (snd (Layout.domain_box p0)) y -> (snd (snd (Layout.observable p0))) y=Some addr -> ((((1)*(1))*c0)+(((1)*(fst y))*c1)+(((1)*(fst (snd y)))*c2)+((p0*(fst y))*c3)+((p0*(fst (snd y)))*c4))=addr.

Theorem all_members_agree : forall z0 z1 : Z, agrees ((0)+(0)) ((0)+(((1)*z0))) ((1)+(((-1)*z0))) ((0)+(((-1)*z1))) ((1)+(((1)*z1))).

Proof. intros z0 z1. unfold agrees.

  intros p0 Hd [u0 [u1 []]] addr Hb Hr.

  cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within Layout.box0 Layout.forwards0 Layout.pull0 Layout.box1 Layout.guard1 Layout.step1 Layout.back1 Layout.forwards1 Layout.pull1 Layout.root_element Layout.read_element Layout.observable Layout.domain_box] in Hb,Hr |- *. simplify_guards.

  repeat match type of Hr with context [if ?b then _ else _] => destruct b eqn:?; cbn beta iota zeta in Hr; try discriminate end.

  all: try discriminate; simplify_guards; apply live_address_inj in Hr; subst addr;

    repeat rewrite xor_same by lia; unfold xor_forward; cbn [Z.pow_pos Pos.iter] ;

    repeat match goal with |- context [2^?n] => let t:=eval vm_compute in (2^n) in progress change (2^n) with t end;

    repeat match goal with H:?a mod ?b=0 |- _ => progress rewrite H end;

    try (assert (u0=0) by lia; subst u0);

    try (assert (u1=0) by lia; subst u1);

    repeat rewrite ?Z.lxor_0_r; reduce_digits; first [ring|nia]. Qed.

Print Assumptions all_members_agree.

Theorem only_these_members : forall c0 c1 c2 c3 c4 : Z, agrees c0 c1 c2 c3 c4 -> exists z0 z1 : Z, (c0=((0)+(0)) /\ (c1=((0)+(((1)*z0))) /\ (c2=((1)+(((-1)*z0))) /\ (c3=((0)+(((-1)*z1))) /\ (c4=((1)+(((1)*z1))) /\ True))))).

Proof. intros c0 c1 c2 c3 c4 All. unfold agrees in All.

  pose proof (All (1) ltac:(repeat split; nia) ((0),((0),tt)) (0) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row0.

  assert (Linear0: (((1)*c0))=(0)). { etransitivity; [|exact Row0]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All (3) ltac:(repeat split; nia) ((1),((1),tt)) (4) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row1.

  assert (Linear1: (((1)*c0)+((1)*c1)+((1)*c2)+((3)*c3)+((3)*c4))=(4)). { etransitivity; [|exact Row1]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All (16) ltac:(repeat split; nia) ((14),((14),tt)) (238) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row2.

  assert (Linear2: (((1)*c0)+((14)*c1)+((14)*c2)+((224)*c3)+((224)*c4))=(238)). { etransitivity; [|exact Row2]; cbv beta iota zeta delta [fst snd]; ring. }

  exists (((1)*c1)), (((-1)*c3)).

  repeat split; lia. Qed.

Print Assumptions only_these_members.
