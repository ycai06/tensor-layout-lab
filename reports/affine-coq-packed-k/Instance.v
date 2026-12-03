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

Lemma view_well_formed : (0<p0 /\ (0<p1 /\ (0<(3) /\ (0<(4) /\ (0<(32) /\ ((1)<>0 /\ (0<(1) /\ (0<=(1)<(3) /\ (0<=(1)+(1)*((1)-1)<(3) /\ (0<((1)*(4)) /\ True)))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ (within (4) (fst (snd (snd (snd v)))) /\ (within (32) (fst (snd (snd (snd (snd v))))) /\ True)))))).

Definition forwards0 (x y:(Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ (within (4) (fst (snd (snd (snd v)))) /\ (within (32) (fst (snd (snd (snd (snd v))))) /\ True)))))).

Definition separate1 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd (snd v)))),((fst (snd (snd (snd (snd v))))),tt)))),(fst (snd (snd v))))).

Definition restore1 := (fun v : ((Z * (Z * (Z * (Z * unit)%type)%type)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),((fst (snd (snd (fst v)))),((fst (snd (snd (snd (fst v))))),tt)))))).

Definition destination1 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd (snd v)))),((fst (snd (snd (snd (snd v))))),tt)))),(fst (snd (snd v))))).

Definition step1 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> Prop := (axis_forward separate1 destination1 (sliced (1) (1))).

Definition back1 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type := (axis_backward restore1 destination1 (unslice (1) (1))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ (within (32) (fst (snd (snd (snd v)))) /\ True)))))) (sx:=(within (3))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; reflexivity.
  - intros [[u0 [u1 [u2 [u3 []]]]] a]; reflexivity.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ (within ((1)*(4)) (fst (snd (snd v))) /\ (within (32) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate2 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd (snd (snd v))))),tt))),((fst (snd (snd v))),(fst (snd (snd (snd v))))))).

Definition restore2 := (fun v : ((Z * (Z * (Z * unit)%type)%type)%type * (Z*Z)%type)%type => ((fst (fst v)),((fst (snd (fst v))),((fst (snd v)),((snd (snd v)),((fst (snd (snd (fst v)))),tt)))))).

Definition destination2 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd (snd v)))),tt))),(fst (snd (snd v))))).

Definition step2 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (merged (4))).

Definition back2 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type := (axis_backward restore2 destination2 (split_index (4))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ (within (32) (fst (snd (snd v))) /\ True))))) (sx:=(both (within (1)) (within (4)))) (ty:=(within ((1)*(4)))).
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; reflexivity.
  - intros [[u0 [u1 [u2 []]]] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within p0 (fst v) /\ (within ((1)*(4)) (fst (snd v)) /\ (within p1 (fst (snd (snd v))) /\ (within (32) (fst (snd (snd (snd v)))) /\ True))))).

Definition to3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => ((fst v),((fst (snd (snd v))),((fst (snd v)),((fst (snd (snd (snd v)))),tt))))).

Definition inv3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => ((fst v),((fst (snd (snd v))),((fst (snd v)),((fst (snd (snd (snd v)))),tt))))).

Definition step3 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (fun x y=>to3 x=y).

Definition back3 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (fun y=>Some (inv3 y)).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. apply bijection_correct.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box2 box3 to3 inv3 fst snd]; intuition.
  - intros [u0 [u1 [u2 [u3 []]]]] _; reflexivity.
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type) := (0)+(((((fst x)*p1+(fst (snd x)))*(3)+(fst (snd (snd x))))*(4)+(fst (snd (snd (snd x)))))*(32)+(fst (snd (snd (snd (snd x)))))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull3 y).

Theorem read_agrees_with_forward : forall y, box3 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards3 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct3. Qed.

Definition observable := ((p0,(p1,tt)),((p0,(((1)*(4)),(p1,((32),tt)))),read_element)).

Definition domain_box := ((p0,(p1,tt)), box3).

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

Definition agrees (c0 c1 c2 c3 c4:Z) : Prop := forall p0 p1 : Z, ((1)<=p0 /\ ((1)<=p1 /\ True)) -> forall y addr, (snd (Layout.domain_box p0 p1)) y -> (snd (snd (Layout.observable p0 p1))) y=Some addr -> ((((1)*(1))*c0)+((p1*(fst y))*c1)+(((1)*(fst (snd y)))*c2)+(((1)*(fst (snd (snd y))))*c3)+(((1)*(fst (snd (snd (snd y)))))*c4))=addr.

Theorem all_members_agree : agrees ((128)+(0)) ((384)+(0)) ((32)+(0)) ((384)+(0)) ((1)+(0)).

Proof. unfold agrees.

  intros p0 p1 Hd [u0 [u1 [u2 [u3 []]]]] addr Hb Hr.

  cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within Layout.box0 Layout.forwards0 Layout.pull0 Layout.box1 Layout.separate1 Layout.restore1 Layout.destination1 Layout.step1 Layout.back1 Layout.forwards1 Layout.pull1 Layout.box2 Layout.separate2 Layout.restore2 Layout.destination2 Layout.step2 Layout.back2 Layout.forwards2 Layout.pull2 Layout.box3 Layout.to3 Layout.inv3 Layout.step3 Layout.back3 Layout.forwards3 Layout.pull3 Layout.root_element Layout.read_element Layout.observable Layout.domain_box] in Hb,Hr |- *. simplify_guards.

  repeat match type of Hr with context [if ?b then _ else _] => destruct b eqn:?; cbn beta iota zeta in Hr; try discriminate end.

  all: try discriminate; simplify_guards; apply live_address_inj in Hr; subst addr;

    repeat rewrite xor_same by lia; unfold xor_forward; cbn [Z.pow_pos Pos.iter] ;

    repeat match goal with |- context [2^?n] => let t:=eval vm_compute in (2^n) in progress change (2^n) with t end;

    repeat match goal with H:?a mod ?b=0 |- _ => progress rewrite H end;

    try (assert (u0=0) by lia; subst u0);

    try (assert (u1=0) by lia; subst u1);

    try (assert (u2=0) by lia; subst u2);

    try (assert (u3=0) by lia; subst u3);

    repeat rewrite ?Z.lxor_0_r; reduce_digits; first [ring|nia]. Qed.

Print Assumptions all_members_agree.

Theorem only_these_members : forall c0 c1 c2 c3 c4 : Z, agrees c0 c1 c2 c3 c4 -> (c0=((128)+(0)) /\ (c1=((384)+(0)) /\ (c2=((32)+(0)) /\ (c3=((384)+(0)) /\ (c4=((1)+(0)) /\ True))))).

Proof. intros c0 c1 c2 c3 c4 All. unfold agrees in All.

  pose proof (All (1) (1) ltac:(repeat split; nia) ((0),((0),((0),((0),tt)))) (128) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row0.

  assert (Linear0: (((1)*c0))=(128)). { etransitivity; [|exact Row0]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All (3) (64) ltac:(repeat split; nia) ((0),((0),((62),((0),tt)))) (23936) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row1.

  assert (Linear1: (((1)*c0)+((62)*c3))=(23936)). { etransitivity; [|exact Row1]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All (51) (64) ltac:(repeat split; nia) ((32),((0),((62),((0),tt)))) (810368) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row2.

  assert (Linear2: (((1)*c0)+((2048)*c1)+((62)*c3))=(810368)). { etransitivity; [|exact Row2]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All (1) (1) ltac:(repeat split; nia) ((0),((1),((0),((1),tt)))) (161) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row3.

  assert (Linear3: (((1)*c0)+((1)*c2)+((1)*c4))=(161)). { etransitivity; [|exact Row3]; cbv beta iota zeta delta [fst snd]; ring. }

  pose proof (All (1) (1) ltac:(repeat split; nia) ((0),((0),((0),((1),tt)))) (129) ltac:(repeat split; vm_compute; congruence || constructor) eq_refl) as Row4.

  assert (Linear4: (((1)*c0)+((1)*c4))=(129)). { etransitivity; [|exact Row4]; cbv beta iota zeta delta [fst snd]; ring. }

  repeat split; lia. Qed.

Print Assumptions only_these_members.
