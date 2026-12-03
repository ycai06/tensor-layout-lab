From Coq Require Import ZArith Bool Lia Ring List.
Import ListNotations.

From LayoutLab Require Import Guarded.

Open Scope Z_scope.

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

End SelectedView.

Print Assumptions view_well_formed.

Print Assumptions read_agrees_with_forward.

Example shape_sample0 : fst (snd (observable (3) (5))) = (1,(1,(8,(16,tt)))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable (3) (5)))) [(0,(0,(0,(0,tt)))); (0,(0,(0,(1,tt)))); (0,(0,(0,(2,tt)))); (0,(0,(0,(3,tt)))); (0,(0,(0,(4,tt)))); (0,(0,(0,(5,tt)))); (0,(0,(0,(6,tt)))); (0,(0,(0,(7,tt)))); (0,(0,(0,(8,tt)))); (0,(0,(0,(9,tt)))); (0,(0,(0,(10,tt)))); (0,(0,(0,(11,tt)))); (0,(0,(0,(12,tt)))); (0,(0,(0,(13,tt)))); (0,(0,(0,(14,tt)))); (0,(0,(0,(15,tt)))); (0,(0,(1,(0,tt)))); (0,(0,(1,(1,tt)))); (0,(0,(1,(2,tt)))); (0,(0,(1,(3,tt)))); (0,(0,(1,(4,tt)))); (0,(0,(1,(5,tt)))); (0,(0,(1,(6,tt)))); (0,(0,(1,(7,tt)))); (0,(0,(1,(8,tt)))); (0,(0,(1,(9,tt)))); (0,(0,(1,(10,tt)))); (0,(0,(1,(11,tt)))); (0,(0,(1,(12,tt)))); (0,(0,(1,(13,tt)))); (0,(0,(1,(14,tt)))); (0,(0,(1,(15,tt)))); (0,(0,(2,(0,tt)))); (0,(0,(2,(1,tt)))); (0,(0,(2,(2,tt)))); (0,(0,(2,(3,tt)))); (0,(0,(2,(4,tt)))); (0,(0,(2,(5,tt)))); (0,(0,(2,(6,tt)))); (0,(0,(2,(7,tt)))); (0,(0,(2,(8,tt)))); (0,(0,(2,(9,tt)))); (0,(0,(2,(10,tt)))); (0,(0,(2,(11,tt)))); (0,(0,(2,(12,tt)))); (0,(0,(2,(13,tt)))); (0,(0,(2,(14,tt)))); (0,(0,(2,(15,tt)))); (0,(0,(3,(0,tt)))); (0,(0,(3,(1,tt)))); (0,(0,(3,(2,tt)))); (0,(0,(3,(3,tt)))); (0,(0,(3,(4,tt)))); (0,(0,(3,(5,tt)))); (0,(0,(3,(6,tt)))); (0,(0,(3,(7,tt)))); (0,(0,(3,(8,tt)))); (0,(0,(3,(9,tt)))); (0,(0,(3,(10,tt)))); (0,(0,(3,(11,tt)))); (0,(0,(3,(12,tt)))); (0,(0,(3,(13,tt)))); (0,(0,(3,(14,tt)))); (0,(0,(3,(15,tt)))); (0,(0,(4,(0,tt)))); (0,(0,(4,(1,tt)))); (0,(0,(4,(2,tt)))); (0,(0,(4,(3,tt)))); (0,(0,(4,(4,tt)))); (0,(0,(4,(5,tt)))); (0,(0,(4,(6,tt)))); (0,(0,(4,(7,tt)))); (0,(0,(4,(8,tt)))); (0,(0,(4,(9,tt)))); (0,(0,(4,(10,tt)))); (0,(0,(4,(11,tt)))); (0,(0,(4,(12,tt)))); (0,(0,(4,(13,tt)))); (0,(0,(4,(14,tt)))); (0,(0,(4,(15,tt)))); (0,(0,(5,(0,tt)))); (0,(0,(5,(1,tt)))); (0,(0,(5,(2,tt)))); (0,(0,(5,(3,tt)))); (0,(0,(5,(4,tt)))); (0,(0,(5,(5,tt)))); (0,(0,(5,(6,tt)))); (0,(0,(5,(7,tt)))); (0,(0,(5,(8,tt)))); (0,(0,(5,(9,tt)))); (0,(0,(5,(10,tt)))); (0,(0,(5,(11,tt)))); (0,(0,(5,(12,tt)))); (0,(0,(5,(13,tt)))); (0,(0,(5,(14,tt)))); (0,(0,(5,(15,tt)))); (0,(0,(6,(0,tt)))); (0,(0,(6,(1,tt)))); (0,(0,(6,(2,tt)))); (0,(0,(6,(3,tt)))); (0,(0,(6,(4,tt)))); (0,(0,(6,(5,tt)))); (0,(0,(6,(6,tt)))); (0,(0,(6,(7,tt)))); (0,(0,(6,(8,tt)))); (0,(0,(6,(9,tt)))); (0,(0,(6,(10,tt)))); (0,(0,(6,(11,tt)))); (0,(0,(6,(12,tt)))); (0,(0,(6,(13,tt)))); (0,(0,(6,(14,tt)))); (0,(0,(6,(15,tt)))); (0,(0,(7,(0,tt)))); (0,(0,(7,(1,tt)))); (0,(0,(7,(2,tt)))); (0,(0,(7,(3,tt)))); (0,(0,(7,(4,tt)))); (0,(0,(7,(5,tt)))); (0,(0,(7,(6,tt)))); (0,(0,(7,(7,tt)))); (0,(0,(7,(8,tt)))); (0,(0,(7,(9,tt)))); (0,(0,(7,(10,tt)))); (0,(0,(7,(11,tt)))); (0,(0,(7,(12,tt)))); (0,(0,(7,(13,tt)))); (0,(0,(7,(14,tt)))); (0,(0,(7,(15,tt))))] = [Some (0); Some (1); Some (2); None; None; None; None; None; None; None; None; None; None; None; None; None; Some (5); Some (6); Some (7); Some (8); None; None; None; None; None; None; None; None; None; None; None; None; Some (10); Some (11); Some (12); Some (13); Some (14); None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
