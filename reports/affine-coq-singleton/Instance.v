From Coq Require Import ZArith Bool Lia Ring.

From LayoutLab Require Import Guarded.

Open Scope Z_scope.

Module Layout.



Section SelectedView.

Lemma view_well_formed : (0<(1) /\ (0<(8) /\ True)).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (8) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (17)+(((fst x)*(91))+((fst (snd x))*(-2))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull0 y).

Theorem read_agrees_with_forward : forall y, box0 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards0 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct0. Qed.

Definition observable := (tt,(((1),((8),tt)),read_element)).

Definition domain_box := (tt, box0).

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

Definition agrees (c0 c1 c2:Z) : Prop := True -> forall y addr, (snd (Layout.domain_box )) y -> (snd (snd (Layout.observable ))) y=Some addr -> ((((1)*(1))*c0)+(((1)*(fst y))*c1)+(((1)*(fst (snd y)))*c2))=addr.

Theorem all_members_agree : forall z0 : Z, agrees ((17)+(0)) ((0)+(((-1)*z0))) ((-2)+(0)).

Proof. intros z0. unfold agrees.

  intros  Hd [u0 [u1 []]] addr Hb Hr.

  cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within Layout.box0 Layout.forwards0 Layout.pull0 Layout.root_element Layout.read_element Layout.observable Layout.domain_box] in Hb,Hr |- *. simplify_guards.

  repeat match type of Hr with context [if ?b then _ else _] => destruct b eqn:?; cbn beta iota zeta in Hr; try discriminate end.

  all: try discriminate; simplify_guards; apply live_address_inj in Hr; subst addr;

    repeat rewrite xor_same by lia; unfold xor_forward; cbn [Z.pow_pos Pos.iter] ;

    repeat match goal with |- context [2^?n] => let t:=eval vm_compute in (2^n) in progress change (2^n) with t end;

    repeat match goal with H:?a mod ?b=0 |- _ => progress rewrite H end;

    try (assert (u0=0) by lia; subst u0);

    try (assert (u1=0) by lia; subst u1);

    repeat rewrite ?Z.lxor_0_r; reduce_digits; first [ring|nia]. Qed.

Print Assumptions all_members_agree.

Theorem only_these_members : forall c0 c1 c2 : Z, agrees c0 c1 c2 -> exists z0 : Z, (c0=((17)+(0)) /\ (c1=((0)+(((-1)*z0))) /\ (c2=((-2)+(0)) /\ True))).

Proof. intros c0 c1 c2 All. unfold agrees in All.

  pose proof (All  ltac:(repeat split; nia) ((0),((0),tt)) (17) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row0.

  assert (Linear0: (((1)*c0))=(17)). { etransitivity; [|exact Row0]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All  ltac:(repeat split; nia) ((0),((1),tt)) (15) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row1.

  assert (Linear1: (((1)*c0)+((1)*c2))=(15)). { etransitivity; [|exact Row1]; cbv beta iota zeta delta [fst snd]; ring. }

  exists (((-1)*c1)).

  repeat split; lia. Qed.

Print Assumptions only_these_members.
