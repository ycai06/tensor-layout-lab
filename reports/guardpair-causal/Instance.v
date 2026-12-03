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

Lemma view_well_formed : (0<p0 /\ (0<p1 /\ (0<(tiles p0 (8)) /\ (0<(8) /\ (0<(tiles p1 (16)) /\ (0<(16) /\ True)))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ True))).

Definition guard1 (v:(Z * (Z * unit)%type)%type) := (Z.leb (fst (snd v)) ((fst v) + (p1 - p0))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (8) (fst (snd v)) /\ (within p1 (fst (snd (snd v))) /\ True)))).

Definition separate2 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition restore2 := (fun v : ((Z * unit)%type * Z)%type => ((snd v),((fst (fst v)),tt))).

Definition destination2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd (snd v))),tt),((fst v),(fst (snd v))))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (tiled (8))).

Definition back2 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore2 destination2 (untile p0 (8))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within p1 (fst v) /\ True))) (sx:=(within p0)) (ty:=(both (within (tiles p0 (8))) (within (8)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (8) (fst (snd v)) /\ (within (tiles p1 (16)) (fst (snd (snd v))) /\ (within (16) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore3 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),tt)),((fst (snd (snd v))),(fst (snd (snd (snd v))))))).

Definition step3 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (tiled (16))).

Definition back3 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore3 destination3 (untile p1 (16))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (8) (fst (snd v)) /\ True)))) (sx:=(within p1)) (ty:=(both (within (tiles p1 (16))) (within (16)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (tiles p1 (16)) (fst (snd v)) /\ (within (8) (fst (snd (snd v))) /\ (within (16) (fst (snd (snd (snd v)))) /\ True))))).

Definition to4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => ((fst v),((fst (snd (snd v))),((fst (snd v)),((fst (snd (snd (snd v)))),tt))))).

Definition inv4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => ((fst v),((fst (snd (snd v))),((fst (snd v)),((fst (snd (snd (snd v)))),tt))))).

Definition step4 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (fun x y=>to4 x=y).

Definition back4 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (fun y=>Some (inv4 y)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. apply bijection_correct.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box3 box4 to4 inv4 fst snd]; intuition.
  - intros [u0 [u1 [u2 [u3 []]]]] _; reflexivity.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (0)+((fst x)*p1+(fst (snd x))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull4 y).

Theorem read_agrees_with_forward : forall y, box4 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards4 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct4. Qed.

Definition observable := ((p0,(p1,tt)),(((tiles p0 (8)),((tiles p1 (16)),((8),((16),tt)))),read_element)).

Definition domain_box := ((p0,(p1,tt)), box4).

End SelectedView.


End Left.

Module Right.



Theorem declared_domain_has_instance : exists p0 p1 : Z, ((1) <= p0 /\ ((1) <= p1 /\ True)).

Proof. exists (1), (1); repeat split; vm_compute; discriminate || reflexivity || congruence. Qed.

Section SelectedView.

Variables p0 p1 : Z.

Hypothesis domain0 : (1) <= p0.

Hypothesis domain1 : (1) <= p1.

Lemma view_well_formed : (0<p0 /\ (0<p1 /\ (0<(tiles p0 (8)) /\ (0<(8) /\ (0<(tiles p1 (16)) /\ (0<(16) /\ True)))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within p1 (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (8) (fst (snd v)) /\ (within p1 (fst (snd (snd v))) /\ True)))).

Definition separate1 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition restore1 := (fun v : ((Z * unit)%type * Z)%type => ((snd v),((fst (fst v)),tt))).

Definition destination1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd (snd v))),tt),((fst v),(fst (snd v))))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate1 destination1 (tiled (8))).

Definition back1 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore1 destination1 (untile p0 (8))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within p1 (fst v) /\ True))) (sx:=(within p0)) (ty:=(both (within (tiles p0 (8))) (within (8)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (8) (fst (snd v)) /\ (within (tiles p1 (16)) (fst (snd (snd v))) /\ (within (16) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore2 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination2 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),tt)),((fst (snd (snd v))),(fst (snd (snd (snd v))))))).

Definition step2 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (tiled (16))).

Definition back2 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore2 destination2 (untile p1 (16))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (8) (fst (snd v)) /\ True)))) (sx:=(within p1)) (ty:=(both (within (tiles p1 (16))) (within (16)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (tiles p1 (16)) (fst (snd v)) /\ (within (8) (fst (snd (snd v))) /\ (within (16) (fst (snd (snd (snd v)))) /\ True))))).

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

Definition box4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles p0 (8)) (fst v) /\ (within (tiles p1 (16)) (fst (snd v)) /\ (within (8) (fst (snd (snd v))) /\ (within (16) (fst (snd (snd (snd v)))) /\ True))))).

Definition guard4 (v:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := (Z.leb (((16) * (fst (snd v))) + (fst (snd (snd (snd v))))) ((((8) * (fst v)) + (fst (snd (snd v)))) + (p1 - p0))).

Definition step4 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard4 x=true).

Definition back4 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (fun y=>if guard4 y then Some y else None).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. apply mask_correct.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (0)+((fst x)*p1+(fst (snd x))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull4 y).

Theorem read_agrees_with_forward : forall y, box4 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards4 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct4. Qed.

Definition observable := ((p0,(p1,tt)),(((tiles p0 (8)),((tiles p1 (16)),((8),((16),tt)))),read_element)).

Definition domain_box := ((p0,(p1,tt)), box4).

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

Proof. cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within left_shape right_shape left_read right_read Left.box0 Left.forwards0 Left.pull0 Left.box1 Left.guard1 Left.step1 Left.back1 Left.forwards1 Left.pull1 Left.box2 Left.separate2 Left.restore2 Left.destination2 Left.step2 Left.back2 Left.forwards2 Left.pull2 Left.box3 Left.separate3 Left.restore3 Left.destination3 Left.step3 Left.back3 Left.forwards3 Left.pull3 Left.box4 Left.to4 Left.inv4 Left.step4 Left.back4 Left.forwards4 Left.pull4 Left.root_element Left.read_element Left.observable Left.domain_box Right.box0 Right.forwards0 Right.pull0 Right.box1 Right.separate1 Right.restore1 Right.destination1 Right.step1 Right.back1 Right.forwards1 Right.pull1 Right.box2 Right.separate2 Right.restore2 Right.destination2 Right.step2 Right.back2 Right.forwards2 Right.pull2 Right.box3 Right.to3 Right.inv3 Right.step3 Right.back3 Right.forwards3 Right.pull3 Right.box4 Right.guard4 Right.step4 Right.back4 Right.forwards4 Right.pull4 Right.root_element Right.read_element Right.observable Right.domain_box]; repeat f_equal; try ring; try lia. Qed.

Theorem equal_boxes : forall y, snd (Left.domain_box p0 p1) y <-> snd (Right.domain_box p0 p1) y.

Proof. intros [u0 [u1 [u2 [u3 []]]]]. cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within left_shape right_shape left_read right_read Left.box0 Left.forwards0 Left.pull0 Left.box1 Left.guard1 Left.step1 Left.back1 Left.forwards1 Left.pull1 Left.box2 Left.separate2 Left.restore2 Left.destination2 Left.step2 Left.back2 Left.forwards2 Left.pull2 Left.box3 Left.separate3 Left.restore3 Left.destination3 Left.step3 Left.back3 Left.forwards3 Left.pull3 Left.box4 Left.to4 Left.inv4 Left.step4 Left.back4 Left.forwards4 Left.pull4 Left.root_element Left.read_element Left.observable Left.domain_box Right.box0 Right.forwards0 Right.pull0 Right.box1 Right.separate1 Right.restore1 Right.destination1 Right.step1 Right.back1 Right.forwards1 Right.pull1 Right.box2 Right.separate2 Right.restore2 Right.destination2 Right.step2 Right.back2 Right.forwards2 Right.pull2 Right.box3 Right.to3 Right.inv3 Right.step3 Right.back3 Right.forwards3 Right.pull3 Right.box4 Right.guard4 Right.step4 Right.back4 Right.forwards4 Right.pull4 Right.root_element Right.read_element Right.observable Right.domain_box]; first [tauto | intuition nia]. Qed.

Theorem equal_observations : forall y, snd (Left.domain_box p0 p1) y -> left_read y = right_read y.

Proof. intros [u0 [u1 [u2 [u3 []]]]] Hy. cbv beta iota zeta delta [fst snd map_option bind axis_backward untile split_index unpad unslice both within left_shape right_shape left_read right_read Left.box0 Left.forwards0 Left.pull0 Left.box1 Left.guard1 Left.step1 Left.back1 Left.forwards1 Left.pull1 Left.box2 Left.separate2 Left.restore2 Left.destination2 Left.step2 Left.back2 Left.forwards2 Left.pull2 Left.box3 Left.separate3 Left.restore3 Left.destination3 Left.step3 Left.back3 Left.forwards3 Left.pull3 Left.box4 Left.to4 Left.inv4 Left.step4 Left.back4 Left.forwards4 Left.pull4 Left.root_element Left.read_element Left.observable Left.domain_box Right.box0 Right.forwards0 Right.pull0 Right.box1 Right.separate1 Right.restore1 Right.destination1 Right.step1 Right.back1 Right.forwards1 Right.pull1 Right.box2 Right.separate2 Right.restore2 Right.destination2 Right.step2 Right.back2 Right.forwards2 Right.pull2 Right.box3 Right.to3 Right.inv3 Right.step3 Right.back3 Right.forwards3 Right.pull3 Right.box4 Right.guard4 Right.step4 Right.back4 Right.forwards4 Right.pull4 Right.root_element Right.read_element Right.observable Right.domain_box] in Hy |- *. simplify_guards.

  split_read_guards; simplify_guards; try reflexivity; try lia;

  reduce_digits; try reflexivity; try lia; repeat first [solve [reflexivity | ring | nia] | progress f_equal]. Qed.

End Pair.

Print Assumptions equal_shapes.

Print Assumptions equal_boxes.

Print Assumptions equal_observations.
