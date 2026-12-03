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

End SelectedView.

Print Assumptions view_well_formed.

Print Assumptions read_agrees_with_forward.

Example shape_sample0 : fst (snd (observable (1) (2))) = (1,(4,(2,(32,tt)))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable (1) (2)))) [(0,(0,(0,(0,tt)))); (0,(0,(0,(1,tt)))); (0,(0,(0,(2,tt)))); (0,(0,(0,(3,tt)))); (0,(0,(0,(4,tt)))); (0,(0,(0,(5,tt)))); (0,(0,(0,(6,tt)))); (0,(0,(0,(7,tt)))); (0,(0,(0,(8,tt)))); (0,(0,(0,(9,tt)))); (0,(0,(0,(10,tt)))); (0,(0,(0,(11,tt)))); (0,(0,(0,(12,tt)))); (0,(0,(0,(13,tt)))); (0,(0,(0,(14,tt)))); (0,(0,(0,(15,tt)))); (0,(0,(0,(16,tt)))); (0,(0,(0,(17,tt)))); (0,(0,(0,(18,tt)))); (0,(0,(0,(19,tt)))); (0,(0,(0,(20,tt)))); (0,(0,(0,(21,tt)))); (0,(0,(0,(22,tt)))); (0,(0,(0,(23,tt)))); (0,(0,(0,(24,tt)))); (0,(0,(0,(25,tt)))); (0,(0,(0,(26,tt)))); (0,(0,(0,(27,tt)))); (0,(0,(0,(28,tt)))); (0,(0,(0,(29,tt)))); (0,(0,(0,(30,tt)))); (0,(0,(0,(31,tt)))); (0,(0,(1,(0,tt)))); (0,(0,(1,(1,tt)))); (0,(0,(1,(2,tt)))); (0,(0,(1,(3,tt)))); (0,(0,(1,(4,tt)))); (0,(0,(1,(5,tt)))); (0,(0,(1,(6,tt)))); (0,(0,(1,(7,tt)))); (0,(0,(1,(8,tt)))); (0,(0,(1,(9,tt)))); (0,(0,(1,(10,tt)))); (0,(0,(1,(11,tt)))); (0,(0,(1,(12,tt)))); (0,(0,(1,(13,tt)))); (0,(0,(1,(14,tt)))); (0,(0,(1,(15,tt)))); (0,(0,(1,(16,tt)))); (0,(0,(1,(17,tt)))); (0,(0,(1,(18,tt)))); (0,(0,(1,(19,tt)))); (0,(0,(1,(20,tt)))); (0,(0,(1,(21,tt)))); (0,(0,(1,(22,tt)))); (0,(0,(1,(23,tt)))); (0,(0,(1,(24,tt)))); (0,(0,(1,(25,tt)))); (0,(0,(1,(26,tt)))); (0,(0,(1,(27,tt)))); (0,(0,(1,(28,tt)))); (0,(0,(1,(29,tt)))); (0,(0,(1,(30,tt)))); (0,(0,(1,(31,tt)))); (0,(1,(0,(0,tt)))); (0,(1,(0,(1,tt)))); (0,(1,(0,(2,tt)))); (0,(1,(0,(3,tt)))); (0,(1,(0,(4,tt)))); (0,(1,(0,(5,tt)))); (0,(1,(0,(6,tt)))); (0,(1,(0,(7,tt)))); (0,(1,(0,(8,tt)))); (0,(1,(0,(9,tt)))); (0,(1,(0,(10,tt)))); (0,(1,(0,(11,tt)))); (0,(1,(0,(12,tt)))); (0,(1,(0,(13,tt)))); (0,(1,(0,(14,tt)))); (0,(1,(0,(15,tt)))); (0,(1,(0,(16,tt)))); (0,(1,(0,(17,tt)))); (0,(1,(0,(18,tt)))); (0,(1,(0,(19,tt)))); (0,(1,(0,(20,tt)))); (0,(1,(0,(21,tt)))); (0,(1,(0,(22,tt)))); (0,(1,(0,(23,tt)))); (0,(1,(0,(24,tt)))); (0,(1,(0,(25,tt)))); (0,(1,(0,(26,tt)))); (0,(1,(0,(27,tt)))); (0,(1,(0,(28,tt)))); (0,(1,(0,(29,tt)))); (0,(1,(0,(30,tt)))); (0,(1,(0,(31,tt)))); (0,(1,(1,(0,tt)))); (0,(1,(1,(1,tt)))); (0,(1,(1,(2,tt)))); (0,(1,(1,(3,tt)))); (0,(1,(1,(4,tt)))); (0,(1,(1,(5,tt)))); (0,(1,(1,(6,tt)))); (0,(1,(1,(7,tt)))); (0,(1,(1,(8,tt)))); (0,(1,(1,(9,tt)))); (0,(1,(1,(10,tt)))); (0,(1,(1,(11,tt)))); (0,(1,(1,(12,tt)))); (0,(1,(1,(13,tt)))); (0,(1,(1,(14,tt)))); (0,(1,(1,(15,tt)))); (0,(1,(1,(16,tt)))); (0,(1,(1,(17,tt)))); (0,(1,(1,(18,tt)))); (0,(1,(1,(19,tt)))); (0,(1,(1,(20,tt)))); (0,(1,(1,(21,tt)))); (0,(1,(1,(22,tt)))); (0,(1,(1,(23,tt)))); (0,(1,(1,(24,tt)))); (0,(1,(1,(25,tt)))); (0,(1,(1,(26,tt)))); (0,(1,(1,(27,tt)))); (0,(1,(1,(28,tt)))); (0,(1,(1,(29,tt)))); (0,(1,(1,(30,tt)))); (0,(1,(1,(31,tt)))); (0,(2,(0,(0,tt)))); (0,(2,(0,(1,tt)))); (0,(2,(0,(2,tt)))); (0,(2,(0,(3,tt)))); (0,(2,(0,(4,tt)))); (0,(2,(0,(5,tt)))); (0,(2,(0,(6,tt)))); (0,(2,(0,(7,tt)))); (0,(2,(0,(8,tt)))); (0,(2,(0,(9,tt)))); (0,(2,(0,(10,tt)))); (0,(2,(0,(11,tt)))); (0,(2,(0,(12,tt)))); (0,(2,(0,(13,tt)))); (0,(2,(0,(14,tt)))); (0,(2,(0,(15,tt)))); (0,(2,(0,(16,tt)))); (0,(2,(0,(17,tt)))); (0,(2,(0,(18,tt)))); (0,(2,(0,(19,tt)))); (0,(2,(0,(20,tt)))); (0,(2,(0,(21,tt)))); (0,(2,(0,(22,tt)))); (0,(2,(0,(23,tt)))); (0,(2,(0,(24,tt)))); (0,(2,(0,(25,tt)))); (0,(2,(0,(26,tt)))); (0,(2,(0,(27,tt)))); (0,(2,(0,(28,tt)))); (0,(2,(0,(29,tt)))); (0,(2,(0,(30,tt)))); (0,(2,(0,(31,tt)))); (0,(2,(1,(0,tt)))); (0,(2,(1,(1,tt)))); (0,(2,(1,(2,tt)))); (0,(2,(1,(3,tt)))); (0,(2,(1,(4,tt)))); (0,(2,(1,(5,tt)))); (0,(2,(1,(6,tt)))); (0,(2,(1,(7,tt)))); (0,(2,(1,(8,tt)))); (0,(2,(1,(9,tt)))); (0,(2,(1,(10,tt)))); (0,(2,(1,(11,tt)))); (0,(2,(1,(12,tt)))); (0,(2,(1,(13,tt)))); (0,(2,(1,(14,tt)))); (0,(2,(1,(15,tt)))); (0,(2,(1,(16,tt)))); (0,(2,(1,(17,tt)))); (0,(2,(1,(18,tt)))); (0,(2,(1,(19,tt)))); (0,(2,(1,(20,tt)))); (0,(2,(1,(21,tt)))); (0,(2,(1,(22,tt)))); (0,(2,(1,(23,tt)))); (0,(2,(1,(24,tt)))); (0,(2,(1,(25,tt)))); (0,(2,(1,(26,tt)))); (0,(2,(1,(27,tt)))); (0,(2,(1,(28,tt)))); (0,(2,(1,(29,tt)))); (0,(2,(1,(30,tt)))); (0,(2,(1,(31,tt)))); (0,(3,(0,(0,tt)))); (0,(3,(0,(1,tt)))); (0,(3,(0,(2,tt)))); (0,(3,(0,(3,tt)))); (0,(3,(0,(4,tt)))); (0,(3,(0,(5,tt)))); (0,(3,(0,(6,tt)))); (0,(3,(0,(7,tt)))); (0,(3,(0,(8,tt)))); (0,(3,(0,(9,tt)))); (0,(3,(0,(10,tt)))); (0,(3,(0,(11,tt)))); (0,(3,(0,(12,tt)))); (0,(3,(0,(13,tt)))); (0,(3,(0,(14,tt)))); (0,(3,(0,(15,tt)))); (0,(3,(0,(16,tt)))); (0,(3,(0,(17,tt)))); (0,(3,(0,(18,tt)))); (0,(3,(0,(19,tt)))); (0,(3,(0,(20,tt)))); (0,(3,(0,(21,tt)))); (0,(3,(0,(22,tt)))); (0,(3,(0,(23,tt)))); (0,(3,(0,(24,tt)))); (0,(3,(0,(25,tt)))); (0,(3,(0,(26,tt)))); (0,(3,(0,(27,tt)))); (0,(3,(0,(28,tt)))); (0,(3,(0,(29,tt)))); (0,(3,(0,(30,tt)))); (0,(3,(0,(31,tt)))); (0,(3,(1,(0,tt)))); (0,(3,(1,(1,tt)))); (0,(3,(1,(2,tt)))); (0,(3,(1,(3,tt)))); (0,(3,(1,(4,tt)))); (0,(3,(1,(5,tt)))); (0,(3,(1,(6,tt)))); (0,(3,(1,(7,tt)))); (0,(3,(1,(8,tt)))); (0,(3,(1,(9,tt)))); (0,(3,(1,(10,tt)))); (0,(3,(1,(11,tt)))); (0,(3,(1,(12,tt)))); (0,(3,(1,(13,tt)))); (0,(3,(1,(14,tt)))); (0,(3,(1,(15,tt)))); (0,(3,(1,(16,tt)))); (0,(3,(1,(17,tt)))); (0,(3,(1,(18,tt)))); (0,(3,(1,(19,tt)))); (0,(3,(1,(20,tt)))); (0,(3,(1,(21,tt)))); (0,(3,(1,(22,tt)))); (0,(3,(1,(23,tt)))); (0,(3,(1,(24,tt)))); (0,(3,(1,(25,tt)))); (0,(3,(1,(26,tt)))); (0,(3,(1,(27,tt)))); (0,(3,(1,(28,tt)))); (0,(3,(1,(29,tt)))); (0,(3,(1,(30,tt)))); (0,(3,(1,(31,tt))))] = [Some (128); Some (129); Some (130); Some (131); Some (132); Some (133); Some (134); Some (135); Some (136); Some (137); Some (138); Some (139); Some (140); Some (141); Some (142); Some (143); Some (144); Some (145); Some (146); Some (147); Some (148); Some (149); Some (150); Some (151); Some (152); Some (153); Some (154); Some (155); Some (156); Some (157); Some (158); Some (159); Some (512); Some (513); Some (514); Some (515); Some (516); Some (517); Some (518); Some (519); Some (520); Some (521); Some (522); Some (523); Some (524); Some (525); Some (526); Some (527); Some (528); Some (529); Some (530); Some (531); Some (532); Some (533); Some (534); Some (535); Some (536); Some (537); Some (538); Some (539); Some (540); Some (541); Some (542); Some (543); Some (160); Some (161); Some (162); Some (163); Some (164); Some (165); Some (166); Some (167); Some (168); Some (169); Some (170); Some (171); Some (172); Some (173); Some (174); Some (175); Some (176); Some (177); Some (178); Some (179); Some (180); Some (181); Some (182); Some (183); Some (184); Some (185); Some (186); Some (187); Some (188); Some (189); Some (190); Some (191); Some (544); Some (545); Some (546); Some (547); Some (548); Some (549); Some (550); Some (551); Some (552); Some (553); Some (554); Some (555); Some (556); Some (557); Some (558); Some (559); Some (560); Some (561); Some (562); Some (563); Some (564); Some (565); Some (566); Some (567); Some (568); Some (569); Some (570); Some (571); Some (572); Some (573); Some (574); Some (575); Some (192); Some (193); Some (194); Some (195); Some (196); Some (197); Some (198); Some (199); Some (200); Some (201); Some (202); Some (203); Some (204); Some (205); Some (206); Some (207); Some (208); Some (209); Some (210); Some (211); Some (212); Some (213); Some (214); Some (215); Some (216); Some (217); Some (218); Some (219); Some (220); Some (221); Some (222); Some (223); Some (576); Some (577); Some (578); Some (579); Some (580); Some (581); Some (582); Some (583); Some (584); Some (585); Some (586); Some (587); Some (588); Some (589); Some (590); Some (591); Some (592); Some (593); Some (594); Some (595); Some (596); Some (597); Some (598); Some (599); Some (600); Some (601); Some (602); Some (603); Some (604); Some (605); Some (606); Some (607); Some (224); Some (225); Some (226); Some (227); Some (228); Some (229); Some (230); Some (231); Some (232); Some (233); Some (234); Some (235); Some (236); Some (237); Some (238); Some (239); Some (240); Some (241); Some (242); Some (243); Some (244); Some (245); Some (246); Some (247); Some (248); Some (249); Some (250); Some (251); Some (252); Some (253); Some (254); Some (255); Some (608); Some (609); Some (610); Some (611); Some (612); Some (613); Some (614); Some (615); Some (616); Some (617); Some (618); Some (619); Some (620); Some (621); Some (622); Some (623); Some (624); Some (625); Some (626); Some (627); Some (628); Some (629); Some (630); Some (631); Some (632); Some (633); Some (634); Some (635); Some (636); Some (637); Some (638); Some (639)].

Proof. vm_compute; reflexivity. Qed.
