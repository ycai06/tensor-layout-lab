From Coq Require Import ZArith Bool Lia Ring List.
Import ListNotations.

From LayoutLab Require Import Guarded.

Open Scope Z_scope.

Theorem declared_domain_has_instance : exists p0 : Z, ((1) <= p0 /\ True).

Proof. exists (1); repeat split; vm_compute; discriminate || reflexivity || congruence. Qed.

Section SelectedView.

Variables p0 : Z.

Hypothesis domain0 : (1) <= p0.

Lemma view_well_formed : (0<p0 /\ (0<(4) /\ (0<(1) /\ (0<=(2) /\ (0<=(1) /\ (0<((2)+p0+(1)) /\ ((-1)<>0 /\ (0<=(p0 + (1))<((2)+p0+(1)) /\ (0<=(p0 + (1))+(-1)*(p0-1)<((2)+p0+(1)) /\ ((1)=1 /\ (0<(3) /\ ((4) mod (2^(2))=0 /\ (0<(tiles p0 (3)) /\ (0<((3)*(3)) /\ True)))))))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within p0 (fst v) /\ (within (4) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((2)+p0+(1)) (fst v) /\ (within (4) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore1 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate1 destination1 (padded (2))).

Definition back1 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore1 destination1 (unpad p0 (2))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within p0)) (ty:=(within ((2)+p0+(1)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within p0 (fst v) /\ (within (4) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore2 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step2 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (sliced (p0 + (1)) (-1))).

Definition back2 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore2 destination2 (unslice (p0 + (1)) (-1))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within ((2)+p0+(1)))) (ty:=(within p0)).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within p0 (fst v) /\ (within (4) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore3 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition step3 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (fun x (_:Z)=>x=0)).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore3 destination3 (fun _:Z=>Some 0)).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within p0 (fst v) /\ (within (4) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(within (3))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - replace (1) with 1 by (unfold tiles in *; nia). apply broadcast_correct.
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within p0 (fst v) /\ (within (4) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition restore4 := (fun v : ((Z * unit)%type * (Z*Z)%type)%type => ((fst (fst v)),((fst (snd v)),((snd (snd v)),tt)))).

Definition destination4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (fun x y : Z*Z => snd y=snd x /\ fst y=xor_forward (2) (fst x) (snd x))).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore4 destination4 (fun y : Z*Z => Some (xor_backward (2) (fst y) (snd y),snd y))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within p0 (fst v) /\ True))) (sx:=(both (within (4)) (within (3)))) (ty:=(both (within (4)) (within (3)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 []] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply swizzle_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles p0 (3)) (fst v) /\ (within (3) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore5 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination5 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt)),((fst v),(fst (snd v))))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (tiled (3))).

Definition back5 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore5 destination5 (untile p0 (3))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within p0)) (ty:=(both (within (tiles p0 (3))) (within (3)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (4) (fst v) /\ (within (tiles p0 (3)) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ True))))).

Definition to6 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => ((fst (snd (snd v))),((fst v),((fst (snd (snd (snd v)))),((fst (snd v)),tt))))).

Definition inv6 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => ((fst (snd v)),((fst (snd (snd (snd v)))),((fst v),((fst (snd (snd v))),tt))))).

Definition step6 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (fun x y=>to6 x=y).

Definition back6 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (fun y=>Some (inv6 y)).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. apply bijection_correct.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box5 box6 to6 inv6 fst snd]; intuition.
  - intros [u0 [u1 [u2 [u3 []]]]] _; reflexivity.
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition box7 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (tiles p0 (3)) (fst (snd v)) /\ (within ((3)*(3)) (fst (snd (snd v))) /\ True)))).

Definition separate7 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),tt)),((fst (snd (snd v))),(fst (snd (snd (snd v))))))).

Definition restore7 := (fun v : ((Z * (Z * unit)%type)%type * (Z*Z)%type)%type => ((fst (fst v)),((fst (snd (fst v))),((fst (snd v)),((snd (snd v)),tt))))).

Definition destination7 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition step7 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate7 destination7 (merged (3))).

Definition back7 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (axis_backward restore7 destination7 (split_index (3))).

Lemma stage7_correct : correct box6 box7 step7 back7.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step7,back7. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (tiles p0 (3)) (fst (snd v)) /\ True)))) (sx:=(both (within (3)) (within (3)))) (ty:=(within ((3)*(3)))).
  - intros [u0 [u1 [u2 [u3 []]]]]; reflexivity.
  - intros [[u0 [u1 []]] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box6 both separate7 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box7 both destination7 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards7 := compose box6 forwards6 step7.

Definition pull7 := bind back7 pull6.

Lemma correct7 : correct box0 box7 forwards7 pull7.
Proof. apply correct_compose; [exact correct6|exact stage7_correct]. Qed.

Definition box8 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (tiles p0 (3)) (fst (snd v)) /\ (within ((3)*(3)) (fst (snd (snd v))) /\ True)))).

Definition guard8 (v:(Z * (Z * (Z * unit)%type)%type)%type) := (Z.eqb ((fst (snd (snd v))) mod (2)) (0)).

Definition step8 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard8 x=true).

Definition back8 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>if guard8 y then Some y else None).

Lemma stage8_correct : correct box7 box8 step8 back8.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step8,back8. apply mask_correct.
Qed.

Definition forwards8 := compose box7 forwards7 step8.

Definition pull8 := bind back8 pull7.

Lemma correct8 : correct box0 box8 forwards8 pull8.
Proof. apply correct_compose; [exact correct7|exact stage8_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (7)+(((fst x)*(40))+((fst (snd x))*(-2))+((fst (snd (snd x)))*(0))).

Definition read_element (y:(Z * (Z * (Z * unit)%type)%type)%type) := map_option root_element (pull8 y).

Theorem read_agrees_with_forward : forall y, box8 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards8 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct8. Qed.

Definition observable := ((p0,tt),(((4),((tiles p0 (3)),(((3)*(3)),tt))),read_element)).

End SelectedView.

Print Assumptions view_well_formed.

Print Assumptions read_agrees_with_forward.

Example shape_sample0 : fst (snd (observable (1))) = (4,(1,(9,tt))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable (1)))) [(0,(0,(0,tt))); (0,(0,(1,tt))); (0,(0,(2,tt))); (0,(0,(3,tt))); (0,(0,(4,tt))); (0,(0,(5,tt))); (0,(0,(6,tt))); (0,(0,(7,tt))); (0,(0,(8,tt))); (1,(0,(0,tt))); (1,(0,(1,tt))); (1,(0,(2,tt))); (1,(0,(3,tt))); (1,(0,(4,tt))); (1,(0,(5,tt))); (1,(0,(6,tt))); (1,(0,(7,tt))); (1,(0,(8,tt))); (2,(0,(0,tt))); (2,(0,(1,tt))); (2,(0,(2,tt))); (2,(0,(3,tt))); (2,(0,(4,tt))); (2,(0,(5,tt))); (2,(0,(6,tt))); (2,(0,(7,tt))); (2,(0,(8,tt))); (3,(0,(0,tt))); (3,(0,(1,tt))); (3,(0,(2,tt))); (3,(0,(3,tt))); (3,(0,(4,tt))); (3,(0,(5,tt))); (3,(0,(6,tt))); (3,(0,(7,tt))); (3,(0,(8,tt)))] = [Some (7); None; None; None; None; None; Some (3); None; None; Some (5); None; None; None; None; None; Some (1); None; None; Some (3); None; None; None; None; None; Some (7); None; None; Some (1); None; None; None; None; None; Some (5); None; None].

Proof. vm_compute; reflexivity. Qed.

Example shape_sample1 : fst (snd (observable (4))) = (4,(2,(9,tt))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample1 : List.map (snd (snd (observable (4)))) [(0,(0,(0,tt))); (0,(0,(1,tt))); (0,(0,(2,tt))); (0,(0,(3,tt))); (0,(0,(4,tt))); (0,(0,(5,tt))); (0,(0,(6,tt))); (0,(0,(7,tt))); (0,(0,(8,tt))); (0,(1,(0,tt))); (0,(1,(1,tt))); (0,(1,(2,tt))); (0,(1,(3,tt))); (0,(1,(4,tt))); (0,(1,(5,tt))); (0,(1,(6,tt))); (0,(1,(7,tt))); (0,(1,(8,tt))); (1,(0,(0,tt))); (1,(0,(1,tt))); (1,(0,(2,tt))); (1,(0,(3,tt))); (1,(0,(4,tt))); (1,(0,(5,tt))); (1,(0,(6,tt))); (1,(0,(7,tt))); (1,(0,(8,tt))); (1,(1,(0,tt))); (1,(1,(1,tt))); (1,(1,(2,tt))); (1,(1,(3,tt))); (1,(1,(4,tt))); (1,(1,(5,tt))); (1,(1,(6,tt))); (1,(1,(7,tt))); (1,(1,(8,tt))); (2,(0,(0,tt))); (2,(0,(1,tt))); (2,(0,(2,tt))); (2,(0,(3,tt))); (2,(0,(4,tt))); (2,(0,(5,tt))); (2,(0,(6,tt))); (2,(0,(7,tt))); (2,(0,(8,tt))); (2,(1,(0,tt))); (2,(1,(1,tt))); (2,(1,(2,tt))); (2,(1,(3,tt))); (2,(1,(4,tt))); (2,(1,(5,tt))); (2,(1,(6,tt))); (2,(1,(7,tt))); (2,(1,(8,tt))); (3,(0,(0,tt))); (3,(0,(1,tt))); (3,(0,(2,tt))); (3,(0,(3,tt))); (3,(0,(4,tt))); (3,(0,(5,tt))); (3,(0,(6,tt))); (3,(0,(7,tt))); (3,(0,(8,tt))); (3,(1,(0,tt))); (3,(1,(1,tt))); (3,(1,(2,tt))); (3,(1,(3,tt))); (3,(1,(4,tt))); (3,(1,(5,tt))); (3,(1,(6,tt))); (3,(1,(7,tt))); (3,(1,(8,tt)))] = [Some (127); None; Some (47); None; Some (85); None; Some (123); None; Some (43); Some (7); None; None; None; None; None; Some (3); None; None; Some (125); None; Some (45); None; Some (87); None; Some (121); None; Some (41); Some (5); None; None; None; None; None; Some (1); None; None; Some (123); None; Some (43); None; Some (81); None; Some (127); None; Some (47); Some (3); None; None; None; None; None; Some (7); None; None; Some (121); None; Some (41); None; Some (83); None; Some (125); None; Some (45); Some (1); None; None; None; None; None; Some (5); None; None].

Proof. vm_compute; reflexivity. Qed.

Example shape_sample2 : fst (snd (observable (6))) = (4,(2,(9,tt))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample2 : List.map (snd (snd (observable (6)))) [(0,(0,(0,tt))); (0,(0,(1,tt))); (0,(0,(2,tt))); (0,(0,(3,tt))); (0,(0,(4,tt))); (0,(0,(5,tt))); (0,(0,(6,tt))); (0,(0,(7,tt))); (0,(0,(8,tt))); (0,(1,(0,tt))); (0,(1,(1,tt))); (0,(1,(2,tt))); (0,(1,(3,tt))); (0,(1,(4,tt))); (0,(1,(5,tt))); (0,(1,(6,tt))); (0,(1,(7,tt))); (0,(1,(8,tt))); (1,(0,(0,tt))); (1,(0,(1,tt))); (1,(0,(2,tt))); (1,(0,(3,tt))); (1,(0,(4,tt))); (1,(0,(5,tt))); (1,(0,(6,tt))); (1,(0,(7,tt))); (1,(0,(8,tt))); (1,(1,(0,tt))); (1,(1,(1,tt))); (1,(1,(2,tt))); (1,(1,(3,tt))); (1,(1,(4,tt))); (1,(1,(5,tt))); (1,(1,(6,tt))); (1,(1,(7,tt))); (1,(1,(8,tt))); (2,(0,(0,tt))); (2,(0,(1,tt))); (2,(0,(2,tt))); (2,(0,(3,tt))); (2,(0,(4,tt))); (2,(0,(5,tt))); (2,(0,(6,tt))); (2,(0,(7,tt))); (2,(0,(8,tt))); (2,(1,(0,tt))); (2,(1,(1,tt))); (2,(1,(2,tt))); (2,(1,(3,tt))); (2,(1,(4,tt))); (2,(1,(5,tt))); (2,(1,(6,tt))); (2,(1,(7,tt))); (2,(1,(8,tt))); (3,(0,(0,tt))); (3,(0,(1,tt))); (3,(0,(2,tt))); (3,(0,(3,tt))); (3,(0,(4,tt))); (3,(0,(5,tt))); (3,(0,(6,tt))); (3,(0,(7,tt))); (3,(0,(8,tt))); (3,(1,(0,tt))); (3,(1,(1,tt))); (3,(1,(2,tt))); (3,(1,(3,tt))); (3,(1,(4,tt))); (3,(1,(5,tt))); (3,(1,(6,tt))); (3,(1,(7,tt))); (3,(1,(8,tt)))] = [Some (207); None; Some (127); None; Some (165); None; Some (203); None; Some (123); Some (87); None; Some (7); None; Some (45); None; Some (83); None; Some (3); Some (205); None; Some (125); None; Some (167); None; Some (201); None; Some (121); Some (85); None; Some (5); None; Some (47); None; Some (81); None; Some (1); Some (203); None; Some (123); None; Some (161); None; Some (207); None; Some (127); Some (83); None; Some (3); None; Some (41); None; Some (87); None; Some (7); Some (201); None; Some (121); None; Some (163); None; Some (205); None; Some (125); Some (81); None; Some (1); None; Some (43); None; Some (85); None; Some (5)].

Proof. vm_compute; reflexivity. Qed.
