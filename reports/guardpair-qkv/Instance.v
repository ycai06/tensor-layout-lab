From Coq Require Import ZArith Bool Lia Ring.

From LayoutLab Require Import Guarded.

Open Scope Z_scope.

Module Left.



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


End Left.

Module Right.



Theorem declared_domain_has_instance : exists p0 p1 : Z, ((1) <= p0 /\ ((1) <= p1 /\ True)).

Proof. exists (1), (1); repeat split; vm_compute; discriminate || reflexivity || congruence. Qed.

Section SelectedView.

Variables p0 p1 : Z.

Hypothesis domain0 : (1) <= p0.

Hypothesis domain1 : (1) <= p1.

Lemma view_well_formed : (0<p0 /\ (0<(4) /\ (0<p1 /\ (0<(32) /\ True)))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within p0 (fst v) /\ (within (4) (fst (snd v)) /\ (within p1 (fst (snd (snd v))) /\ (within (32) (fst (snd (snd (snd v)))) /\ True))))).

Definition forwards0 (x y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition root_element (x:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := (128)+(((fst x)*(p1 * (384)))+((fst (snd x))*(32))+((fst (snd (snd x)))*(384))+((fst (snd (snd (snd x))))*(1))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull0 y).

Theorem read_agrees_with_forward : forall y, box0 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards0 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct0. Qed.

Definition observable := ((p0,(p1,tt)),((p0,((4),(p1,((32),tt)))),read_element)).

Definition domain_box := ((p0,(p1,tt)), box0).

End SelectedView.


End Right.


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


Section Pair.

Variables p0 p1 : Z.

Hypothesis bound0 : (1) <= p0.

Hypothesis bound1 : (1) <= p1.

Definition left_shape := fst (snd (Left.observable p0 p1)).

Definition left_read y := map_option (fun z:Z => ((1):Z,z)) (snd (snd (Left.observable p0 p1)) y).

Definition right_shape := fst (snd (Right.observable p0 p1)).

Definition right_read y := map_option (fun z:Z => ((1):Z,z)) (snd (snd (Right.observable p0 p1)) y).

Theorem equal_shapes : left_shape = right_shape.

Proof. cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within left_shape right_shape left_read right_read Left.box0 Left.forwards0 Left.pull0 Left.box1 Left.separate1 Left.restore1 Left.destination1 Left.step1 Left.back1 Left.forwards1 Left.pull1 Left.box2 Left.separate2 Left.restore2 Left.destination2 Left.step2 Left.back2 Left.forwards2 Left.pull2 Left.box3 Left.to3 Left.inv3 Left.step3 Left.back3 Left.forwards3 Left.pull3 Left.root_element Left.read_element Left.observable Left.domain_box Right.box0 Right.forwards0 Right.pull0 Right.root_element Right.read_element Right.observable Right.domain_box]; repeat f_equal; try ring; try lia. Qed.

Theorem equal_boxes : forall y, snd (Left.domain_box p0 p1) y <-> snd (Right.domain_box p0 p1) y.

Proof. intros [u0 [u1 [u2 [u3 []]]]]. cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within left_shape right_shape left_read right_read Left.box0 Left.forwards0 Left.pull0 Left.box1 Left.separate1 Left.restore1 Left.destination1 Left.step1 Left.back1 Left.forwards1 Left.pull1 Left.box2 Left.separate2 Left.restore2 Left.destination2 Left.step2 Left.back2 Left.forwards2 Left.pull2 Left.box3 Left.to3 Left.inv3 Left.step3 Left.back3 Left.forwards3 Left.pull3 Left.root_element Left.read_element Left.observable Left.domain_box Right.box0 Right.forwards0 Right.pull0 Right.root_element Right.read_element Right.observable Right.domain_box]; first [tauto | intuition nia]. Qed.

Theorem equal_observations : forall y, snd (Left.domain_box p0 p1) y -> left_read y = right_read y.

Proof. intros [u0 [u1 [u2 [u3 []]]]] Hy. cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within left_shape right_shape left_read right_read Left.box0 Left.forwards0 Left.pull0 Left.box1 Left.separate1 Left.restore1 Left.destination1 Left.step1 Left.back1 Left.forwards1 Left.pull1 Left.box2 Left.separate2 Left.restore2 Left.destination2 Left.step2 Left.back2 Left.forwards2 Left.pull2 Left.box3 Left.to3 Left.inv3 Left.step3 Left.back3 Left.forwards3 Left.pull3 Left.root_element Left.read_element Left.observable Left.domain_box Right.box0 Right.forwards0 Right.pull0 Right.root_element Right.read_element Right.observable Right.domain_box] in Hy |- *. simplify_guards.

  split_read_guards; simplify_guards; try reflexivity; try lia;

  reduce_digits; try reflexivity; try lia; repeat first [solve [reflexivity | ring | nia] | progress f_equal]. Qed.

End Pair.

Print Assumptions equal_shapes.

Print Assumptions equal_boxes.

Print Assumptions equal_observations.
