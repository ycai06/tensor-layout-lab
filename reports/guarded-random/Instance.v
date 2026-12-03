From Coq Require Import ZArith Bool Lia Ring List.
From LayoutLab Require Import Guarded.
Import ListNotations.
Open Scope Z_scope.
Module Case0.



Section SelectedView.

Lemma view_well_formed : (0<(3) /\ (0<=(2) /\ (0<((2)+(3)+(2)) /\ ((3)<>0 /\ (0<=(0)<((2)+(3)+(2)) /\ (0<=(0)+(3)*((3)-1)<((2)+(3)+(2)) /\ (0<(tiles (3) (2)) /\ (0<(2) /\ ((2) mod (2^(1))=0 /\ ((1)<>0 /\ (0<=(0)<(2) /\ (0<=(0)+(1)*((2)-1)<(2) /\ True)))))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (3) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within ((2)+(3)+(2)) (fst v) /\ True)).

Definition separate1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore1 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step1 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate1 destination1 (padded (2))).

Definition back1 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore1 destination1 (unpad (3) (2))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (3))) (ty:=(within ((2)+(3)+(2)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within (3) (fst v) /\ True)).

Definition separate2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore2 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step2 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate2 destination2 (sliced (0) (3))).

Definition back2 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore2 destination2 (unslice (0) (3))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((2)+(3)+(2)))) (ty:=(within (3))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles (3) (2)) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition separate3 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore3 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination3 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition step3 : (Z * unit)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate3 destination3 (tiled (2))).

Definition back3 : (Z * (Z * unit)%type)%type -> option (Z * unit)%type := (axis_backward restore3 destination3 (untile (3) (2))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (3))) (ty:=(both (within (tiles (3) (2))) (within (2)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles (3) (2)) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition separate4 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst (snd v)),(fst v)))).

Definition restore4 := (fun v : (unit * (Z*Z)%type)%type => ((snd (snd v)),((fst (snd v)),tt))).

Definition destination4 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst (snd v)),(fst v)))).

Definition step4 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate4 destination4 (fun x y : Z*Z => snd y=snd x /\ fst y=xor_forward (1) (fst x) (snd x))).

Definition back4 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore4 destination4 (fun y : Z*Z => Some (xor_backward (1) (fst y) (snd y),snd y))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(both (within (2)) (within (tiles (3) (2))))) (ty:=(both (within (2)) (within (tiles (3) (2))))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[] [a b]]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply swizzle_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles (3) (2)) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition separate5 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore5 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination5 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition step5 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate5 destination5 (sliced (0) (1))).

Definition back5 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore5 destination5 (unslice (0) (1))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (tiles (3) (2)) (fst v) /\ True))) (sx:=(within (2))) (ty:=(within (2))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (0)+(((fst x)*(1))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull5 y).

Theorem read_agrees_with_forward : forall y, box5 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards5 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct5. Qed.

Definition observable := (tt,(((tiles (3) (2)),((2),tt)),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (2,(2,tt)).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,tt)); (0,(1,tt)); (1,(0,tt)); (1,(1,tt))] = [None; Some (1); None; None].

Proof. vm_compute; reflexivity. Qed.
End Case0.
Module Case1.



Section SelectedView.

Lemma view_well_formed : (0<(1) /\ (0<(5) /\ ((-2)<>0 /\ (0<=(0)<(1) /\ (0<=(0)+(-2)*((1)-1)<(1) /\ (0<(tiles (5) (5)) /\ True)))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition guard1 (v:(Z * (Z * (Z * unit)%type)%type)%type) := (Z.eqb (((fst v) + (1)) mod (3)) (1)).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition to2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd (snd v))),((fst (snd v)),((fst v),tt)))).

Definition inv2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd (snd v))),((fst (snd v)),((fst v),tt)))).

Definition step2 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>to2 x=y).

Definition back2 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>Some (inv2 y)).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. apply bijection_correct.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box1 box2 to2 inv2 fst snd]; intuition.
  - intros [u0 [u1 [u2 []]]] _; reflexivity.
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore3 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition step3 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (sliced (0) (-2))).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore3 destination3 (unslice (0) (-2))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore4 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (sliced (0) (-2))).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore4 destination4 (unslice (0) (-2))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (1) (fst v) /\ (within (tiles (5) (5)) (fst (snd v)) /\ (within (5) (fst (snd (snd v))) /\ (within (1) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition restore5 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),tt)))).

Definition destination5 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd (snd (snd v)))),tt)),((fst (snd v)),(fst (snd (snd v)))))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (tiled (5))).

Definition back5 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore5 destination5 (untile (5) (5))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (5))) (ty:=(both (within (tiles (5) (5))) (within (5)))).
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

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (4)+(((fst x)*(0))+((fst (snd x))*(6))+((fst (snd (snd x)))*(-5))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull5 y).

Theorem read_agrees_with_forward : forall y, box5 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards5 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct5. Qed.

Definition observable := (tt,(((1),((tiles (5) (5)),((5),((1),tt)))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (1,(1,(5,(1,tt)))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,(0,tt)))); (0,(0,(1,(0,tt)))); (0,(0,(2,(0,tt)))); (0,(0,(3,(0,tt)))); (0,(0,(4,(0,tt))))] = [Some (4); Some (10); Some (16); Some (22); Some (28)].

Proof. vm_compute; reflexivity. Qed.
End Case1.
Module Case2.



Section SelectedView.

Lemma view_well_formed : (0<(1) /\ (0<=(2) /\ (0<((2)+(1)+(2)) /\ (0<(tiles ((2)+(1)+(2)) (3)) /\ (0<(3) /\ (0<(tiles (tiles ((2)+(1)+(2)) (3)) (1)) /\ ((2)<>0 /\ (0<=(0)<(1) /\ (0<=(0)+(2)*((1)-1)<(1) /\ True))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition to1 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition inv1 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition step1 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>to1 x=y).

Definition back1 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>Some (inv1 y)).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply bijection_correct.
  - intros [u0 []]; cbv beta iota zeta delta [box0 box1 to1 inv1 fst snd]; intuition.
  - intros [u0 []] _; reflexivity.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within ((2)+(1)+(2)) (fst v) /\ True)).

Definition separate2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore2 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step2 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate2 destination2 (padded (2))).

Definition back2 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore2 destination2 (unpad (1) (2))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (1))) (ty:=(within ((2)+(1)+(2)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles ((2)+(1)+(2)) (3)) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition separate3 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore3 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination3 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition step3 : (Z * unit)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate3 destination3 (tiled (3))).

Definition back3 : (Z * (Z * unit)%type)%type -> option (Z * unit)%type := (axis_backward restore3 destination3 (untile ((2)+(1)+(2)) (3))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((2)+(1)+(2)))) (ty:=(both (within (tiles ((2)+(1)+(2)) (3))) (within (3)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (tiles ((2)+(1)+(2)) (3)) (1)) (fst v) /\ (within (1) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate4 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition restore4 := (fun v : ((Z * unit)%type * Z)%type => ((snd v),((fst (fst v)),tt))).

Definition destination4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd (snd v))),tt),((fst v),(fst (snd v))))).

Definition step4 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (tiled (1))).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore4 destination4 (untile (tiles ((2)+(1)+(2)) (3)) (1))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (3) (fst v) /\ True))) (sx:=(within (tiles ((2)+(1)+(2)) (3)))) (ty:=(both (within (tiles (tiles ((2)+(1)+(2)) (3)) (1))) (within (1)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (tiles ((2)+(1)+(2)) (3)) (1)) (fst v) /\ (within (1) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition restore5 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),tt)))).

Definition destination5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (sliced (0) (2))).

Definition back5 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore5 destination5 (unslice (0) (2))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (tiles (tiles ((2)+(1)+(2)) (3)) (1)) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (tiles ((2)+(1)+(2)) (3)) (1)) (fst v) /\ (within (1) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition guard6 (v:(Z * (Z * (Z * unit)%type)%type)%type) := (Z.eqb (((fst v) + (2)) mod (3)) (0)).

Definition step6 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard6 x=true).

Definition back6 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>if guard6 y then Some y else None).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. apply mask_correct.
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (-1)+(((fst x)*(-5))).

Definition read_element (y:(Z * (Z * (Z * unit)%type)%type)%type) := map_option root_element (pull6 y).

Theorem read_agrees_with_forward : forall y, box6 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards6 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct6. Qed.

Definition observable := (tt,(((tiles (tiles ((2)+(1)+(2)) (3)) (1)),((1),((3),tt))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (2,(1,(3,tt))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,tt))); (0,(0,(1,tt))); (0,(0,(2,tt))); (1,(0,(0,tt))); (1,(0,(1,tt))); (1,(0,(2,tt)))] = [None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case2.
Module Case3.



Section SelectedView.

Lemma view_well_formed : (0<(4) /\ ((1)<>0 /\ (0<(1) /\ (0<=(3)<(4) /\ (0<=(3)+(1)*((1)-1)<(4) /\ ((-2)<>0 /\ (0<=(0)<(1) /\ (0<=(0)+(-2)*((1)-1)<(1) /\ True)))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (4) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition separate1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore1 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step1 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate1 destination1 (sliced (3) (1))).

Definition back1 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore1 destination1 (unslice (3) (1))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (4))) (ty:=(within (1))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition separate2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore2 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step2 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate2 destination2 (sliced (0) (-2))).

Definition back2 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore2 destination2 (unslice (0) (-2))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (1))) (ty:=(within (1))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (-2)+(((fst x)*(6))).

Definition read_element (y:(Z * unit)%type) := map_option root_element (pull2 y).

Theorem read_agrees_with_forward : forall y, box2 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards2 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct2. Qed.

Definition observable := (tt,(((1),tt),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (1,tt).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,tt)] = [Some (16)].

Proof. vm_compute; reflexivity. Qed.
End Case3.
Module Case4.



Section SelectedView.

Lemma view_well_formed : (0<(4) /\ (0<(3) /\ (0<(1) /\ (0<((4)*(3)) /\ (0<=(1) /\ (0<((1)+((4)*(3))+(1)) /\ ((1)=1 /\ (0<=(0) /\ (0<=(2) /\ (0<((0)+(3)+(2)) /\ ((-3)<>0 /\ (0<=(3)<((0)+(3)+(2)) /\ (0<=(3)+(-3)*((1)-1)<((0)+(3)+(2)) /\ True))))))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (3) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (3) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition guard1 (v:(Z * (Z * (Z * unit)%type)%type)%type) := (Z.eqb (((fst (snd v)) + (4)) mod (3)) (0)).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * unit)%type)%type => (within ((4)*(3)) (fst v) /\ (within (1) (fst (snd v)) /\ True))).

Definition separate2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd (snd v))),tt),((fst v),(fst (snd v))))).

Definition restore2 := (fun v : ((Z * unit)%type * (Z*Z)%type)%type => ((fst (snd v)),((snd (snd v)),((fst (fst v)),tt)))).

Definition destination2 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition step2 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate2 destination2 (merged (3))).

Definition back2 : (Z * (Z * unit)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore2 destination2 (split_index (3))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (1) (fst v) /\ True))) (sx:=(both (within (4)) (within (3)))) (ty:=(within ((4)*(3)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 []] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * unit)%type)%type => (within ((1)+((4)*(3))+(1)) (fst v) /\ (within (1) (fst (snd v)) /\ True))).

Definition separate3 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition restore3 := (fun v : ((Z * unit)%type * Z)%type => ((snd v),((fst (fst v)),tt))).

Definition destination3 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition step3 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate3 destination3 (padded (1))).

Definition back3 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore3 destination3 (unpad ((4)*(3)) (1))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (1) (fst v) /\ True))) (sx:=(within ((4)*(3)))) (ty:=(within ((1)+((4)*(3))+(1)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * unit)%type)%type => (within ((1)+((4)*(3))+(1)) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition separate4 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore4 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination4 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition step4 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate4 destination4 (fun x (_:Z)=>x=0)).

Definition back4 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore4 destination4 (fun _:Z=>Some 0)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within ((1)+((4)*(3))+(1)) (fst v) /\ True))) (sx:=(within (1))) (ty:=(within (3))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - replace (1) with 1 by (unfold tiles in *; nia). apply broadcast_correct.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * unit)%type)%type => (within ((1)+((4)*(3))+(1)) (fst v) /\ (within ((0)+(3)+(2)) (fst (snd v)) /\ True))).

Definition separate5 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore5 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination5 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition step5 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate5 destination5 (padded (0))).

Definition back5 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore5 destination5 (unpad (3) (0))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within ((1)+((4)*(3))+(1)) (fst v) /\ True))) (sx:=(within (3))) (ty:=(within ((0)+(3)+(2)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * unit)%type)%type => (within ((1)+((4)*(3))+(1)) (fst v) /\ (within (1) (fst (snd v)) /\ True))).

Definition separate6 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore6 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination6 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition step6 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate6 destination6 (sliced (3) (-3))).

Definition back6 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore6 destination6 (unslice (3) (-3))).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within ((1)+((4)*(3))+(1)) (fst v) /\ True))) (sx:=(within ((0)+(3)+(2)))) (ty:=(within (1))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box5 both separate6 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box6 both destination6 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (4)+(((fst x)*(1))+((fst (snd x))*(1))+((fst (snd (snd x)))*(2))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull6 y).

Theorem read_agrees_with_forward : forall y, box6 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards6 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct6. Qed.

Definition observable := (tt,((((1)+((4)*(3))+(1)),((1),tt)),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (14,(1,tt)).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,tt)); (1,(0,tt)); (2,(0,tt)); (3,(0,tt)); (4,(0,tt)); (5,(0,tt)); (6,(0,tt)); (7,(0,tt)); (8,(0,tt)); (9,(0,tt)); (10,(0,tt)); (11,(0,tt)); (12,(0,tt)); (13,(0,tt))] = [None; None; None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case4.
Module Case5.



Section SelectedView.

Lemma view_well_formed : (0<(4) /\ (0<(tiles (4) (2)) /\ (0<(2) /\ (0<(tiles (2) (3)) /\ (0<(3) /\ (0<=(2) /\ (0<((2)+(tiles (4) (2))+(2)) /\ ((tiles (2) (3))=1 /\ (0<(tiles (3) (3)) /\ True))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (4) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles (4) (2)) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition separate1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore1 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination1 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition step1 : (Z * unit)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate1 destination1 (tiled (2))).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * unit)%type := (axis_backward restore1 destination1 (untile (4) (2))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (4))) (ty:=(both (within (tiles (4) (2))) (within (2)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (4) (2)) (fst v) /\ (within (tiles (2) (3)) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate2 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore2 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (tiled (3))).

Definition back2 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore2 destination2 (untile (2) (3))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (tiles (4) (2)) (fst v) /\ True))) (sx:=(within (2))) (ty:=(both (within (tiles (2) (3))) (within (3)))).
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

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((2)+(tiles (4) (2))+(2)) (fst v) /\ (within (tiles (2) (3)) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore3 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step3 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (padded (2))).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore3 destination3 (unpad (tiles (4) (2)) (2))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (tiles (2) (3)) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within (tiles (4) (2)))) (ty:=(within ((2)+(tiles (4) (2))+(2)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((2)+(tiles (4) (2))+(2)) (fst v) /\ (within (3) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition restore4 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),tt)))).

Definition destination4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (fun x (_:Z)=>x=0)).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore4 destination4 (fun _:Z=>Some 0)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within ((2)+(tiles (4) (2))+(2)) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within (tiles (2) (3)))) (ty:=(within (3))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - replace (tiles (2) (3)) with 1 by (unfold tiles in *; nia). apply broadcast_correct.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((2)+(tiles (4) (2))+(2)) (fst v) /\ (within (3) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition to5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst v),((fst (snd (snd v))),((fst (snd v)),tt)))).

Definition inv5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst v),((fst (snd (snd v))),((fst (snd v)),tt)))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>to5 x=y).

Definition back5 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>Some (inv5 y)).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. apply bijection_correct.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 box5 to5 inv5 fst snd]; intuition.
  - intros [u0 [u1 [u2 []]]] _; reflexivity.
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within ((2)+(tiles (4) (2))+(2)) (fst v) /\ (within (3) (fst (snd v)) /\ (within (tiles (3) (3)) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore6 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination6 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),tt)),((fst (snd (snd v))),(fst (snd (snd (snd v))))))).

Definition step6 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate6 destination6 (tiled (3))).

Definition back6 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore6 destination6 (untile (3) (3))).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within ((2)+(tiles (4) (2))+(2)) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within (3))) (ty:=(both (within (tiles (3) (3))) (within (3)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both separate6 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box6 both destination6 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition box7 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within ((2)+(tiles (4) (2))+(2)) (fst v) /\ (within (3) (fst (snd v)) /\ (within (tiles (3) (3)) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ True))))).

Definition guard7 (v:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := (Z.eqb (((fst v) + (5)) mod (3)) (1)).

Definition step7 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard7 x=true).

Definition back7 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (fun y=>if guard7 y then Some y else None).

Lemma stage7_correct : correct box6 box7 step7 back7.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step7,back7. apply mask_correct.
Qed.

Definition forwards7 := compose box6 forwards6 step7.

Definition pull7 := bind back7 pull6.

Lemma correct7 : correct box0 box7 forwards7 pull7.
Proof. apply correct_compose; [exact correct6|exact stage7_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (3)+(((fst x)*(9))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull7 y).

Theorem read_agrees_with_forward : forall y, box7 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards7 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct7. Qed.

Definition observable := (tt,((((2)+(tiles (4) (2))+(2)),((3),((tiles (3) (3)),((3),tt)))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (6,(3,(1,(3,tt)))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,(0,tt)))); (0,(0,(0,(1,tt)))); (0,(0,(0,(2,tt)))); (0,(1,(0,(0,tt)))); (0,(1,(0,(1,tt)))); (0,(1,(0,(2,tt)))); (0,(2,(0,(0,tt)))); (0,(2,(0,(1,tt)))); (0,(2,(0,(2,tt)))); (1,(0,(0,(0,tt)))); (1,(0,(0,(1,tt)))); (1,(0,(0,(2,tt)))); (1,(1,(0,(0,tt)))); (1,(1,(0,(1,tt)))); (1,(1,(0,(2,tt)))); (1,(2,(0,(0,tt)))); (1,(2,(0,(1,tt)))); (1,(2,(0,(2,tt)))); (2,(0,(0,(0,tt)))); (2,(0,(0,(1,tt)))); (2,(0,(0,(2,tt)))); (2,(1,(0,(0,tt)))); (2,(1,(0,(1,tt)))); (2,(1,(0,(2,tt)))); (2,(2,(0,(0,tt)))); (2,(2,(0,(1,tt)))); (2,(2,(0,(2,tt)))); (3,(0,(0,(0,tt)))); (3,(0,(0,(1,tt)))); (3,(0,(0,(2,tt)))); (3,(1,(0,(0,tt)))); (3,(1,(0,(1,tt)))); (3,(1,(0,(2,tt)))); (3,(2,(0,(0,tt)))); (3,(2,(0,(1,tt)))); (3,(2,(0,(2,tt)))); (4,(0,(0,(0,tt)))); (4,(0,(0,(1,tt)))); (4,(0,(0,(2,tt)))); (4,(1,(0,(0,tt)))); (4,(1,(0,(1,tt)))); (4,(1,(0,(2,tt)))); (4,(2,(0,(0,tt)))); (4,(2,(0,(1,tt)))); (4,(2,(0,(2,tt)))); (5,(0,(0,(0,tt)))); (5,(0,(0,(1,tt)))); (5,(0,(0,(2,tt)))); (5,(1,(0,(0,tt)))); (5,(1,(0,(1,tt)))); (5,(1,(0,(2,tt)))); (5,(2,(0,(0,tt)))); (5,(2,(0,(1,tt)))); (5,(2,(0,(2,tt))))] = [None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; Some (3); Some (3); Some (3); Some (12); Some (12); Some (12); None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case5.
Module Case6.



Section SelectedView.

Lemma view_well_formed : (0<(4) /\ (0<(3) /\ ((3)<>0 /\ (0<(1) /\ (0<=(2)<(3) /\ (0<=(2)+(3)*((1)-1)<(3) /\ ((2)<>0 /\ (0<=(3)<(4) /\ (0<=(3)+(2)*((1)-1)<(4) /\ True))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (3) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (3) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore1 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate1 destination1 (sliced (2) (3))).

Definition back1 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore1 destination1 (unslice (2) (3))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within (3))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (3) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore2 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step2 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (sliced (3) (2))).

Definition back2 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore2 destination2 (unslice (3) (2))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (4))) (ty:=(within (1))).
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

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (3) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition to3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst v),((fst (snd v)),((fst (snd (snd v))),tt)))).

Definition inv3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst v),((fst (snd v)),((fst (snd (snd v))),tt)))).

Definition step3 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>to3 x=y).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>Some (inv3 y)).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. apply bijection_correct.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 box3 to3 inv3 fst snd]; intuition.
  - intros [u0 [u1 [u2 []]]] _; reflexivity.
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (-3)+(((fst x)*(-5))+((fst (snd x))*(4))+((fst (snd (snd x)))*(9))).

Definition read_element (y:(Z * (Z * (Z * unit)%type)%type)%type) := map_option root_element (pull3 y).

Theorem read_agrees_with_forward : forall y, box3 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards3 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct3. Qed.

Definition observable := (tt,(((1),((3),((1),tt))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (1,(3,(1,tt))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,tt))); (0,(1,(0,tt))); (0,(2,(0,tt)))] = [Some (0); Some (4); Some (8)].

Proof. vm_compute; reflexivity. Qed.
End Case6.
Module Case7.



Section SelectedView.

Lemma view_well_formed : (0<(5) /\ (0<=(0) /\ (0<((0)+(5)+(0)) /\ (0<=(1) /\ (0<((1)+((0)+(5)+(0))+(1)) /\ True))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (5) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within (5) (fst v) /\ True)).

Definition guard1 (v:(Z * unit)%type) := (Z.eqb (((fst v) + (7)) mod (3)) (2)).

Definition step1 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within ((0)+(5)+(0)) (fst v) /\ True)).

Definition separate2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore2 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step2 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate2 destination2 (padded (0))).

Definition back2 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore2 destination2 (unpad (5) (0))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (5))) (ty:=(within ((0)+(5)+(0)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * unit)%type => (within ((0)+(5)+(0)) (fst v) /\ True)).

Definition to3 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition inv3 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition step3 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>to3 x=y).

Definition back3 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>Some (inv3 y)).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. apply bijection_correct.
  - intros [u0 []]; cbv beta iota zeta delta [box2 box3 to3 inv3 fst snd]; intuition.
  - intros [u0 []] _; reflexivity.
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * unit)%type => (within ((0)+(5)+(0)) (fst v) /\ True)).

Definition to4 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition inv4 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition step4 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>to4 x=y).

Definition back4 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>Some (inv4 y)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. apply bijection_correct.
  - intros [u0 []]; cbv beta iota zeta delta [box3 box4 to4 inv4 fst snd]; intuition.
  - intros [u0 []] _; reflexivity.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * unit)%type => (within ((1)+((0)+(5)+(0))+(1)) (fst v) /\ True)).

Definition separate5 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore5 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination5 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step5 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate5 destination5 (padded (1))).

Definition back5 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore5 destination5 (unpad ((0)+(5)+(0)) (1))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((0)+(5)+(0)))) (ty:=(within ((1)+((0)+(5)+(0))+(1)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (4)+(((fst x)*(3))).

Definition read_element (y:(Z * unit)%type) := map_option root_element (pull5 y).

Theorem read_agrees_with_forward : forall y, box5 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards5 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct5. Qed.

Definition observable := (tt,((((1)+((0)+(5)+(0))+(1)),tt),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (7,tt).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,tt); (1,tt); (2,tt); (3,tt); (4,tt); (5,tt); (6,tt)] = [None; None; Some (7); None; None; Some (16); None].

Proof. vm_compute; reflexivity. Qed.
End Case7.
Module Case8.



Section SelectedView.

Lemma view_well_formed : (0<(4) /\ ((-2)<>0 /\ (0<(1) /\ (0<=(0)<(4) /\ (0<=(0)+(-2)*((1)-1)<(4) /\ ((2)<>0 /\ (0<=(0)<(1) /\ (0<=(0)+(2)*((1)-1)<(1) /\ ((1)=1 /\ (0<(3) /\ True)))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (4) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition separate1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore1 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step1 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate1 destination1 (sliced (0) (-2))).

Definition back1 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore1 destination1 (unslice (0) (-2))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (4))) (ty:=(within (1))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition separate2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore2 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step2 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate2 destination2 (sliced (0) (2))).

Definition back2 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore2 destination2 (unslice (0) (2))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (1))) (ty:=(within (1))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition to3 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition inv3 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition step3 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>to3 x=y).

Definition back3 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>Some (inv3 y)).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. apply bijection_correct.
  - intros [u0 []]; cbv beta iota zeta delta [box2 box3 to3 inv3 fst snd]; intuition.
  - intros [u0 []] _; reflexivity.
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * unit)%type => (within (3) (fst v) /\ True)).

Definition separate4 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore4 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination4 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step4 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate4 destination4 (fun x (_:Z)=>x=0)).

Definition back4 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore4 destination4 (fun _:Z=>Some 0)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (1))) (ty:=(within (3))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - replace (1) with 1 by (unfold tiles in *; nia). apply broadcast_correct.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * unit)%type => (within (3) (fst v) /\ True)).

Definition guard5 (v:(Z * unit)%type) := (Z.eqb (((fst v) + (8)) mod (3)) (1)).

Definition step5 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>x=y /\ guard5 x=true).

Definition back5 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>if guard5 y then Some y else None).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. apply mask_correct.
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (-3)+(((fst x)*(1))).

Definition read_element (y:(Z * unit)%type) := map_option root_element (pull5 y).

Theorem read_agrees_with_forward : forall y, box5 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards5 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct5. Qed.

Definition observable := (tt,(((3),tt),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (3,tt).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,tt); (1,tt); (2,tt)] = [None; None; Some (-3)].

Proof. vm_compute; reflexivity. Qed.
End Case8.
Module Case9.



Section SelectedView.

Lemma view_well_formed : (0<(1) /\ ((2)<>0 /\ (0<=(0)<(1) /\ (0<=(0)+(2)*((1)-1)<(1) /\ (0<=(0) /\ (0<((0)+(1)+(0)) /\ (((0)+(1)+(0))=1 /\ (0<(3) /\ True)))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition separate1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore1 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step1 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate1 destination1 (sliced (0) (2))).

Definition back1 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore1 destination1 (unslice (0) (2))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (1))) (ty:=(within (1))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within ((0)+(1)+(0)) (fst v) /\ True)).

Definition separate2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore2 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step2 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate2 destination2 (padded (0))).

Definition back2 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore2 destination2 (unpad (1) (0))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (1))) (ty:=(within ((0)+(1)+(0)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * unit)%type => (within ((0)+(1)+(0)) (fst v) /\ True)).

Definition to3 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition inv3 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition step3 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>to3 x=y).

Definition back3 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>Some (inv3 y)).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. apply bijection_correct.
  - intros [u0 []]; cbv beta iota zeta delta [box2 box3 to3 inv3 fst snd]; intuition.
  - intros [u0 []] _; reflexivity.
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * unit)%type => (within (3) (fst v) /\ True)).

Definition separate4 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore4 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination4 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step4 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate4 destination4 (fun x (_:Z)=>x=0)).

Definition back4 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore4 destination4 (fun _:Z=>Some 0)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((0)+(1)+(0)))) (ty:=(within (3))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - replace ((0)+(1)+(0)) with 1 by (unfold tiles in *; nia). apply broadcast_correct.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (-5)+(((fst x)*(4))).

Definition read_element (y:(Z * unit)%type) := map_option root_element (pull4 y).

Theorem read_agrees_with_forward : forall y, box4 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards4 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct4. Qed.

Definition observable := (tt,(((3),tt),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (3,tt).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,tt); (1,tt); (2,tt)] = [Some (-5); Some (-5); Some (-5)].

Proof. vm_compute; reflexivity. Qed.
End Case9.
Module Case10.



Section SelectedView.

Lemma view_well_formed : (0<(3) /\ (0<(2) /\ (0<=(2) /\ (0<=(0) /\ (0<((2)+(3)+(0)) /\ (0<(tiles (2) (4)) /\ (0<(4) /\ ((tiles (2) (4))=1 /\ (0<((0)+(4)+(2)) /\ (0<(tiles ((2)+(3)+(0)) (3)) /\ True)))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition guard1 (v:(Z * (Z * unit)%type)%type) := (Z.eqb (((fst (snd v)) + (10)) mod (3)) (1)).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * unit)%type)%type => (within ((2)+(3)+(0)) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition separate2 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition restore2 := (fun v : ((Z * unit)%type * Z)%type => ((snd v),((fst (fst v)),tt))).

Definition destination2 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate2 destination2 (padded (2))).

Definition back2 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore2 destination2 (unpad (3) (2))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (2) (fst v) /\ True))) (sx:=(within (3))) (ty:=(within ((2)+(3)+(0)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((2)+(3)+(0)) (fst v) /\ (within (tiles (2) (4)) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ True)))).

Definition separate3 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore3 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition step3 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (tiled (4))).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore3 destination3 (untile (2) (4))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within ((2)+(3)+(0)) (fst v) /\ True))) (sx:=(within (2))) (ty:=(both (within (tiles (2) (4))) (within (4)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((2)+(3)+(0)) (fst v) /\ (within (4) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ True)))).

Definition separate4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition restore4 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),tt)))).

Definition destination4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (fun x (_:Z)=>x=0)).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore4 destination4 (fun _:Z=>Some 0)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within ((2)+(3)+(0)) (fst v) /\ (within (4) (fst (snd v)) /\ True)))) (sx:=(within (tiles (2) (4)))) (ty:=(within (4))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - replace (tiles (2) (4)) with 1 by (unfold tiles in *; nia). apply broadcast_correct.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((2)+(3)+(0)) (fst v) /\ (within (4) (fst (snd v)) /\ (within ((0)+(4)+(2)) (fst (snd (snd v))) /\ True)))).

Definition separate5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore5 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (padded (0))).

Definition back5 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore5 destination5 (unpad (4) (0))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within ((2)+(3)+(0)) (fst v) /\ (within (4) (fst (snd v)) /\ True)))) (sx:=(within (4))) (ty:=(within ((0)+(4)+(2)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles ((2)+(3)+(0)) (3)) (fst v) /\ (within (3) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ (within ((0)+(4)+(2)) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore6 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination6 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt)),((fst v),(fst (snd v))))).

Definition step6 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate6 destination6 (tiled (3))).

Definition back6 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore6 destination6 (untile ((2)+(3)+(0)) (3))).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within ((0)+(4)+(2)) (fst (snd v)) /\ True)))) (sx:=(within ((2)+(3)+(0)))) (ty:=(both (within (tiles ((2)+(3)+(0)) (3))) (within (3)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both separate6 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box6 both destination6 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (0)+(((fst x)*(3))+((fst (snd x))*(-5))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull6 y).

Theorem read_agrees_with_forward : forall y, box6 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards6 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct6. Qed.

Definition observable := (tt,(((tiles ((2)+(3)+(0)) (3)),((3),((4),(((0)+(4)+(2)),tt)))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (2,(3,(4,(6,tt)))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,(0,tt)))); (0,(0,(0,(1,tt)))); (0,(0,(0,(2,tt)))); (0,(0,(0,(3,tt)))); (0,(0,(0,(4,tt)))); (0,(0,(0,(5,tt)))); (0,(0,(1,(0,tt)))); (0,(0,(1,(1,tt)))); (0,(0,(1,(2,tt)))); (0,(0,(1,(3,tt)))); (0,(0,(1,(4,tt)))); (0,(0,(1,(5,tt)))); (0,(0,(2,(0,tt)))); (0,(0,(2,(1,tt)))); (0,(0,(2,(2,tt)))); (0,(0,(2,(3,tt)))); (0,(0,(2,(4,tt)))); (0,(0,(2,(5,tt)))); (0,(0,(3,(0,tt)))); (0,(0,(3,(1,tt)))); (0,(0,(3,(2,tt)))); (0,(0,(3,(3,tt)))); (0,(0,(3,(4,tt)))); (0,(0,(3,(5,tt)))); (0,(1,(0,(0,tt)))); (0,(1,(0,(1,tt)))); (0,(1,(0,(2,tt)))); (0,(1,(0,(3,tt)))); (0,(1,(0,(4,tt)))); (0,(1,(0,(5,tt)))); (0,(1,(1,(0,tt)))); (0,(1,(1,(1,tt)))); (0,(1,(1,(2,tt)))); (0,(1,(1,(3,tt)))); (0,(1,(1,(4,tt)))); (0,(1,(1,(5,tt)))); (0,(1,(2,(0,tt)))); (0,(1,(2,(1,tt)))); (0,(1,(2,(2,tt)))); (0,(1,(2,(3,tt)))); (0,(1,(2,(4,tt)))); (0,(1,(2,(5,tt)))); (0,(1,(3,(0,tt)))); (0,(1,(3,(1,tt)))); (0,(1,(3,(2,tt)))); (0,(1,(3,(3,tt)))); (0,(1,(3,(4,tt)))); (0,(1,(3,(5,tt)))); (0,(2,(0,(0,tt)))); (0,(2,(0,(1,tt)))); (0,(2,(0,(2,tt)))); (0,(2,(0,(3,tt)))); (0,(2,(0,(4,tt)))); (0,(2,(0,(5,tt)))); (0,(2,(1,(0,tt)))); (0,(2,(1,(1,tt)))); (0,(2,(1,(2,tt)))); (0,(2,(1,(3,tt)))); (0,(2,(1,(4,tt)))); (0,(2,(1,(5,tt)))); (0,(2,(2,(0,tt)))); (0,(2,(2,(1,tt)))); (0,(2,(2,(2,tt)))); (0,(2,(2,(3,tt)))); (0,(2,(2,(4,tt)))); (0,(2,(2,(5,tt)))); (0,(2,(3,(0,tt)))); (0,(2,(3,(1,tt)))); (0,(2,(3,(2,tt)))); (0,(2,(3,(3,tt)))); (0,(2,(3,(4,tt)))); (0,(2,(3,(5,tt)))); (1,(0,(0,(0,tt)))); (1,(0,(0,(1,tt)))); (1,(0,(0,(2,tt)))); (1,(0,(0,(3,tt)))); (1,(0,(0,(4,tt)))); (1,(0,(0,(5,tt)))); (1,(0,(1,(0,tt)))); (1,(0,(1,(1,tt)))); (1,(0,(1,(2,tt)))); (1,(0,(1,(3,tt)))); (1,(0,(1,(4,tt)))); (1,(0,(1,(5,tt)))); (1,(0,(2,(0,tt)))); (1,(0,(2,(1,tt)))); (1,(0,(2,(2,tt)))); (1,(0,(2,(3,tt)))); (1,(0,(2,(4,tt)))); (1,(0,(2,(5,tt)))); (1,(0,(3,(0,tt)))); (1,(0,(3,(1,tt)))); (1,(0,(3,(2,tt)))); (1,(0,(3,(3,tt)))); (1,(0,(3,(4,tt)))); (1,(0,(3,(5,tt)))); (1,(1,(0,(0,tt)))); (1,(1,(0,(1,tt)))); (1,(1,(0,(2,tt)))); (1,(1,(0,(3,tt)))); (1,(1,(0,(4,tt)))); (1,(1,(0,(5,tt)))); (1,(1,(1,(0,tt)))); (1,(1,(1,(1,tt)))); (1,(1,(1,(2,tt)))); (1,(1,(1,(3,tt)))); (1,(1,(1,(4,tt)))); (1,(1,(1,(5,tt)))); (1,(1,(2,(0,tt)))); (1,(1,(2,(1,tt)))); (1,(1,(2,(2,tt)))); (1,(1,(2,(3,tt)))); (1,(1,(2,(4,tt)))); (1,(1,(2,(5,tt)))); (1,(1,(3,(0,tt)))); (1,(1,(3,(1,tt)))); (1,(1,(3,(2,tt)))); (1,(1,(3,(3,tt)))); (1,(1,(3,(4,tt)))); (1,(1,(3,(5,tt)))); (1,(2,(0,(0,tt)))); (1,(2,(0,(1,tt)))); (1,(2,(0,(2,tt)))); (1,(2,(0,(3,tt)))); (1,(2,(0,(4,tt)))); (1,(2,(0,(5,tt)))); (1,(2,(1,(0,tt)))); (1,(2,(1,(1,tt)))); (1,(2,(1,(2,tt)))); (1,(2,(1,(3,tt)))); (1,(2,(1,(4,tt)))); (1,(2,(1,(5,tt)))); (1,(2,(2,(0,tt)))); (1,(2,(2,(1,tt)))); (1,(2,(2,(2,tt)))); (1,(2,(2,(3,tt)))); (1,(2,(2,(4,tt)))); (1,(2,(2,(5,tt)))); (1,(2,(3,(0,tt)))); (1,(2,(3,(1,tt)))); (1,(2,(3,(2,tt)))); (1,(2,(3,(3,tt)))); (1,(2,(3,(4,tt)))); (1,(2,(3,(5,tt))))] = [None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; Some (0); None; None; None; None; None; Some (0); None; None; None; None; None; Some (0); None; None; None; None; None; Some (0); None; None; None; None; None; Some (3); None; None; None; None; None; Some (3); None; None; None; None; None; Some (3); None; None; None; None; None; Some (3); None; None; None; None; None; Some (6); None; None; None; None; None; Some (6); None; None; None; None; None; Some (6); None; None; None; None; None; Some (6); None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case10.
Module Case11.



Section SelectedView.

Lemma view_well_formed : (0<(5) /\ (0<(4) /\ (0<(tiles (4) (3)) /\ (0<(3) /\ (0<=(2) /\ (0<=(0) /\ (0<((2)+(tiles (4) (3))+(0)) /\ True))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within (4) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within (4) (fst (snd v)) /\ True))).

Definition to1 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition inv1 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>to1 x=y).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>Some (inv1 y)).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply bijection_correct.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box0 box1 to1 inv1 fst snd]; intuition.
  - intros [u0 [u1 []]] _; reflexivity.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within (tiles (4) (3)) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate2 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore2 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (tiled (3))).

Definition back2 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore2 destination2 (untile (4) (3))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (5) (fst v) /\ True))) (sx:=(within (4))) (ty:=(both (within (tiles (4) (3))) (within (3)))).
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

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within ((2)+(tiles (4) (3))+(0)) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition restore3 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),tt)))).

Definition destination3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition step3 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (padded (2))).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore3 destination3 (unpad (tiles (4) (3)) (2))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within (tiles (4) (3)))) (ty:=(within ((2)+(tiles (4) (3))+(0)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within ((2)+(tiles (4) (3))+(0)) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition guard4 (v:(Z * (Z * (Z * unit)%type)%type)%type) := (Z.eqb (((fst v) + (11)) mod (3)) (2)).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard4 x=true).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>if guard4 y then Some y else None).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. apply mask_correct.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (-5)+(((fst x)*(-5))+((fst (snd x))*(-1))).

Definition read_element (y:(Z * (Z * (Z * unit)%type)%type)%type) := map_option root_element (pull4 y).

Theorem read_agrees_with_forward : forall y, box4 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards4 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct4. Qed.

Definition observable := (tt,(((5),(((2)+(tiles (4) (3))+(0)),((3),tt))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (5,(4,(3,tt))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,tt))); (0,(0,(1,tt))); (0,(0,(2,tt))); (0,(1,(0,tt))); (0,(1,(1,tt))); (0,(1,(2,tt))); (0,(2,(0,tt))); (0,(2,(1,tt))); (0,(2,(2,tt))); (0,(3,(0,tt))); (0,(3,(1,tt))); (0,(3,(2,tt))); (1,(0,(0,tt))); (1,(0,(1,tt))); (1,(0,(2,tt))); (1,(1,(0,tt))); (1,(1,(1,tt))); (1,(1,(2,tt))); (1,(2,(0,tt))); (1,(2,(1,tt))); (1,(2,(2,tt))); (1,(3,(0,tt))); (1,(3,(1,tt))); (1,(3,(2,tt))); (2,(0,(0,tt))); (2,(0,(1,tt))); (2,(0,(2,tt))); (2,(1,(0,tt))); (2,(1,(1,tt))); (2,(1,(2,tt))); (2,(2,(0,tt))); (2,(2,(1,tt))); (2,(2,(2,tt))); (2,(3,(0,tt))); (2,(3,(1,tt))); (2,(3,(2,tt))); (3,(0,(0,tt))); (3,(0,(1,tt))); (3,(0,(2,tt))); (3,(1,(0,tt))); (3,(1,(1,tt))); (3,(1,(2,tt))); (3,(2,(0,tt))); (3,(2,(1,tt))); (3,(2,(2,tt))); (3,(3,(0,tt))); (3,(3,(1,tt))); (3,(3,(2,tt))); (4,(0,(0,tt))); (4,(0,(1,tt))); (4,(0,(2,tt))); (4,(1,(0,tt))); (4,(1,(1,tt))); (4,(1,(2,tt))); (4,(2,(0,tt))); (4,(2,(1,tt))); (4,(2,(2,tt))); (4,(3,(0,tt))); (4,(3,(1,tt))); (4,(3,(2,tt)))] = [None; None; None; None; None; None; Some (-5); Some (-6); Some (-7); Some (-8); None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; Some (-20); Some (-21); Some (-22); Some (-23); None; None; None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case11.
Module Case12.



Section SelectedView.

Lemma view_well_formed : (0<(1) /\ (0<(2) /\ (0<(3) /\ (0<(tiles (1) (5)) /\ (0<(5) /\ (0<(tiles (5) (2)) /\ (0<((2)*(3)) /\ ((-1)<>0 /\ (0<=(3)<((2)*(3)) /\ (0<=(3)+(-1)*((1)-1)<((2)*(3)) /\ True)))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (2) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore1 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination1 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt)),((fst v),(fst (snd v))))).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate1 destination1 (tiled (5))).

Definition back1 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore1 destination1 (untile (1) (5))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (2) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(both (within (tiles (1) (5))) (within (5)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (tiles (5) (2)) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ (within (2) (fst (snd (snd (snd v)))) /\ (within (3) (fst (snd (snd (snd (snd v))))) /\ True)))))).

Definition separate2 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt))),(fst (snd v)))).

Definition restore2 := (fun v : ((Z * (Z * (Z * unit)%type)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),((fst (snd (snd (fst v)))),tt))))).

Definition destination2 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd (snd (snd v)))),((fst (snd (snd (snd (snd v))))),tt))),((fst (snd v)),(fst (snd (snd v)))))).

Definition step2 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (tiled (2))).

Definition back2 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (axis_backward restore2 destination2 (untile (5) (2))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (2) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True))))) (sx:=(within (5))) (ty:=(both (within (tiles (5) (2))) (within (2)))).
  - intros [u0 [u1 [u2 [u3 []]]]]; reflexivity.
  - intros [[u0 [u1 [u2 []]]] a]; reflexivity.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (tiles (5) (2)) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ (within ((2)*(3)) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate3 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd v))),tt))),((fst (snd (snd (snd v)))),(fst (snd (snd (snd (snd v)))))))).

Definition restore3 := (fun v : ((Z * (Z * (Z * unit)%type)%type)%type * (Z*Z)%type)%type => ((fst (fst v)),((fst (snd (fst v))),((fst (snd (snd (fst v)))),((fst (snd v)),((snd (snd v)),tt)))))).

Definition destination3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd v))),tt))),(fst (snd (snd (snd v)))))).

Definition step3 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (merged (3))).

Definition back3 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type := (axis_backward restore3 destination3 (split_index (3))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (tiles (5) (2)) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ True))))) (sx:=(both (within (2)) (within (3)))) (ty:=(within ((2)*(3)))).
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; reflexivity.
  - intros [[u0 [u1 [u2 []]]] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (tiles (5) (2)) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ (within (1) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd v))),tt))),(fst (snd (snd (snd v)))))).

Definition restore4 := (fun v : ((Z * (Z * (Z * unit)%type)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((fst (snd (snd (fst v)))),((snd v),tt))))).

Definition destination4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd v))),tt))),(fst (snd (snd (snd v)))))).

Definition step4 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (sliced (3) (-1))).

Definition back4 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (axis_backward restore4 destination4 (unslice (3) (-1))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (tiles (5) (2)) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ True))))) (sx:=(within ((2)*(3)))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 [u3 []]]]]; reflexivity.
  - intros [[u0 [u1 [u2 []]]] a]; reflexivity.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (2)+(((fst x)*(5))+((fst (snd x))*(9))+((fst (snd (snd x)))*(3))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull4 y).

Theorem read_agrees_with_forward : forall y, box4 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards4 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct4. Qed.

Definition observable := (tt,(((tiles (1) (5)),((tiles (5) (2)),((2),((1),tt)))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (1,(3,(2,(1,tt)))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,(0,tt)))); (0,(0,(1,(0,tt)))); (0,(1,(0,(0,tt)))); (0,(1,(1,(0,tt)))); (0,(2,(0,(0,tt)))); (0,(2,(1,(0,tt))))] = [Some (11); None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case12.
Module Case13.



Section SelectedView.

Lemma view_well_formed : (0<(3) /\ (0<(tiles (3) (3)) /\ ((-2)<>0 /\ (0<(1) /\ (0<=(0)<(3) /\ (0<=(0)+(-2)*((1)-1)<(3) /\ ((tiles (3) (3))=1 /\ (0<(4) /\ (0<=(0) /\ (0<((0)+(1)+(0)) /\ (((0)+(1)+(0))=1 /\ ((4) mod (2^(2))=0 /\ (0<((4)*(tiles (3) (3))) /\ True))))))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (3) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within (3) (fst v) /\ True)).

Definition guard1 (v:(Z * unit)%type) := (Z.eqb (((fst v) + (13)) mod (3)) (2)).

Definition step1 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles (3) (3)) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition separate2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore2 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination2 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition step2 : (Z * unit)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate2 destination2 (tiled (3))).

Definition back2 : (Z * (Z * unit)%type)%type -> option (Z * unit)%type := (axis_backward restore2 destination2 (untile (3) (3))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (3))) (ty:=(both (within (tiles (3) (3))) (within (3)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (3) (3)) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate3 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore3 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition step3 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (tiled (3))).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore3 destination3 (untile (3) (3))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (tiles (3) (3)) (fst v) /\ True))) (sx:=(within (3))) (ty:=(both (within (tiles (3) (3))) (within (3)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (3) (3)) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore4 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (sliced (0) (-2))).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore4 destination4 (unslice (0) (-2))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (tiles (3) (3)) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ True)))) (sx:=(within (3))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore5 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (fun x (_:Z)=>x=0)).

Definition back5 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore5 destination5 (fun _:Z=>Some 0)).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (tiles (3) (3)) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (tiles (3) (3)))) (ty:=(within (4))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - replace (tiles (3) (3)) with 1 by (unfold tiles in *; nia). apply broadcast_correct.
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ (within ((0)+(1)+(0)) (fst (snd (snd v))) /\ True)))).

Definition separate6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore6 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition step6 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate6 destination6 (padded (0))).

Definition back6 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore6 destination6 (unpad (1) (0))).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(within ((0)+(1)+(0)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both separate6 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box6 both destination6 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition box7 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ True)))).

Definition separate7 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition restore7 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),tt)))).

Definition destination7 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd v)),tt)),(fst (snd (snd v))))).

Definition step7 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate7 destination7 (fun x (_:Z)=>x=0)).

Definition back7 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore7 destination7 (fun _:Z=>Some 0)).

Lemma stage7_correct : correct box6 box7 step7 back7.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step7,back7. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ True)))) (sx:=(within ((0)+(1)+(0)))) (ty:=(within (4))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box6 both separate7 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box7 both destination7 fst snd]; tauto.
  - replace ((0)+(1)+(0)) with 1 by (unfold tiles in *; nia). apply broadcast_correct.
Qed.

Definition forwards7 := compose box6 forwards6 step7.

Definition pull7 := bind back7 pull6.

Lemma correct7 : correct box0 box7 forwards7 pull7.
Proof. apply correct_compose; [exact correct6|exact stage7_correct]. Qed.

Definition box8 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (tiles (3) (3)) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ True)))).

Definition separate8 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd (snd v))),tt),((fst v),(fst (snd v))))).

Definition restore8 := (fun v : ((Z * unit)%type * (Z*Z)%type)%type => ((fst (snd v)),((snd (snd v)),((fst (fst v)),tt)))).

Definition destination8 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd (snd v))),tt),((fst v),(fst (snd v))))).

Definition step8 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate8 destination8 (fun x y : Z*Z => snd y=snd x /\ fst y=xor_forward (2) (fst x) (snd x))).

Definition back8 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore8 destination8 (fun y : Z*Z => Some (xor_backward (2) (fst y) (snd y),snd y))).

Lemma stage8_correct : correct box7 box8 step8 back8.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step8,back8. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (4) (fst v) /\ True))) (sx:=(both (within (4)) (within (tiles (3) (3))))) (ty:=(both (within (4)) (within (tiles (3) (3))))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 []] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box7 both separate8 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box8 both destination8 fst snd]; tauto.
  - apply swizzle_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards8 := compose box7 forwards7 step8.

Definition pull8 := bind back8 pull7.

Lemma correct8 : correct box0 box8 forwards8 pull8.
Proof. apply correct_compose; [exact correct7|exact stage8_correct]. Qed.

Definition box9 := (fun v : (Z * (Z * unit)%type)%type => (within ((4)*(tiles (3) (3))) (fst v) /\ (within (4) (fst (snd v)) /\ True))).

Definition separate9 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd (snd v))),tt),((fst v),(fst (snd v))))).

Definition restore9 := (fun v : ((Z * unit)%type * (Z*Z)%type)%type => ((fst (snd v)),((snd (snd v)),((fst (fst v)),tt)))).

Definition destination9 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition step9 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate9 destination9 (merged (tiles (3) (3)))).

Definition back9 : (Z * (Z * unit)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore9 destination9 (split_index (tiles (3) (3)))).

Lemma stage9_correct : correct box8 box9 step9 back9.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step9,back9. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (4) (fst v) /\ True))) (sx:=(both (within (4)) (within (tiles (3) (3))))) (ty:=(within ((4)*(tiles (3) (3))))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 []] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box8 both separate9 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box9 both destination9 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards9 := compose box8 forwards8 step9.

Definition pull9 := bind back9 pull8.

Lemma correct9 : correct box0 box9 forwards9 pull9.
Proof. apply correct_compose; [exact correct8|exact stage9_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (1)+(((fst x)*(-5))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull9 y).

Theorem read_agrees_with_forward : forall y, box9 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards9 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct9. Qed.

Definition observable := (tt,((((4)*(tiles (3) (3))),((4),tt)),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (4,(4,tt)).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,tt)); (0,(1,tt)); (0,(2,tt)); (0,(3,tt)); (1,(0,tt)); (1,(1,tt)); (1,(2,tt)); (1,(3,tt)); (2,(0,tt)); (2,(1,tt)); (2,(2,tt)); (2,(3,tt)); (3,(0,tt)); (3,(1,tt)); (3,(2,tt)); (3,(3,tt))] = [None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case13.
Module Case14.



Section SelectedView.

Lemma view_well_formed : (0<(1) /\ ((3)<>0 /\ (0<=(0)<(1) /\ (0<=(0)+(3)*((1)-1)<(1) /\ (0<((1)*(1)) /\ ((1)<>0 /\ (0<=(0)<((1)*(1)) /\ (0<=(0)+(1)*((1)-1)<((1)*(1)) /\ (0<(tiles (1) (5)) /\ (0<(5) /\ (0<((tiles (1) (5))*(5)) /\ (0<=(2) /\ (0<=(1) /\ (0<((2)+((tiles (1) (5))*(5))+(1)) /\ ((-2)<>0 /\ (0<=(7)<((2)+((tiles (1) (5))*(5))+(1)) /\ (0<=(7)+(-2)*((1)-1)<((2)+((tiles (1) (5))*(5))+(1)) /\ (0<(tiles (1) (3)) /\ (0<(3) /\ True))))))))))))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (1) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (1) (fst (snd v)) /\ True))).

Definition separate1 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition restore1 := (fun v : ((Z * unit)%type * Z)%type => ((snd v),((fst (fst v)),tt))).

Definition destination1 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate1 destination1 (sliced (0) (3))).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore1 destination1 (unslice (0) (3))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (1) (fst v) /\ True))) (sx:=(within (1))) (ty:=(within (1))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within ((1)*(1)) (fst v) /\ True)).

Definition separate2 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition restore2 := (fun v : (unit * (Z*Z)%type)%type => ((fst (snd v)),((snd (snd v)),tt))).

Definition destination2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * unit)%type -> Prop := (axis_forward separate2 destination2 (merged (1))).

Definition back2 : (Z * unit)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore2 destination2 (split_index (1))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(both (within (1)) (within (1)))) (ty:=(within ((1)*(1)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[] [a b]]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition separate3 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore3 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination3 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step3 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate3 destination3 (sliced (0) (1))).

Definition back3 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore3 destination3 (unslice (0) (1))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((1)*(1)))) (ty:=(within (1))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ True))).

Definition separate4 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore4 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination4 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition step4 : (Z * unit)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate4 destination4 (tiled (5))).

Definition back4 : (Z * (Z * unit)%type)%type -> option (Z * unit)%type := (axis_backward restore4 destination4 (untile (1) (5))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (1))) (ty:=(both (within (tiles (1) (5))) (within (5)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * unit)%type => (within ((tiles (1) (5))*(5)) (fst v) /\ True)).

Definition separate5 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition restore5 := (fun v : (unit * (Z*Z)%type)%type => ((fst (snd v)),((snd (snd v)),tt))).

Definition destination5 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step5 : (Z * (Z * unit)%type)%type -> (Z * unit)%type -> Prop := (axis_forward separate5 destination5 (merged (5))).

Definition back5 : (Z * unit)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore5 destination5 (split_index (5))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(both (within (tiles (1) (5))) (within (5)))) (ty:=(within ((tiles (1) (5))*(5)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[] [a b]]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * unit)%type => (within ((2)+((tiles (1) (5))*(5))+(1)) (fst v) /\ True)).

Definition separate6 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore6 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination6 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step6 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate6 destination6 (padded (2))).

Definition back6 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore6 destination6 (unpad ((tiles (1) (5))*(5)) (2))).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((tiles (1) (5))*(5)))) (ty:=(within ((2)+((tiles (1) (5))*(5))+(1)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box5 both separate6 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box6 both destination6 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition box7 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition separate7 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore7 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination7 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step7 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate7 destination7 (sliced (7) (-2))).

Definition back7 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore7 destination7 (unslice (7) (-2))).

Lemma stage7_correct : correct box6 box7 step7 back7.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step7,back7. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((2)+((tiles (1) (5))*(5))+(1)))) (ty:=(within (1))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box6 both separate7 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box7 both destination7 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards7 := compose box6 forwards6 step7.

Definition pull7 := bind back7 pull6.

Lemma correct7 : correct box0 box7 forwards7 pull7.
Proof. apply correct_compose; [exact correct6|exact stage7_correct]. Qed.

Definition box8 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles (1) (3)) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition separate8 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore8 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination8 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition step8 : (Z * unit)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate8 destination8 (tiled (3))).

Definition back8 : (Z * (Z * unit)%type)%type -> option (Z * unit)%type := (axis_backward restore8 destination8 (untile (1) (3))).

Lemma stage8_correct : correct box7 box8 step8 back8.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step8,back8. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (1))) (ty:=(both (within (tiles (1) (3))) (within (3)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box7 both separate8 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box8 both destination8 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards8 := compose box7 forwards7 step8.

Definition pull8 := bind back8 pull7.

Lemma correct8 : correct box0 box8 forwards8 pull8.
Proof. apply correct_compose; [exact correct7|exact stage8_correct]. Qed.

Definition box9 := (fun v : (Z * (Z * unit)%type)%type => (within (tiles (1) (3)) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition guard9 (v:(Z * (Z * unit)%type)%type) := (Z.eqb (((fst v) + (14)) mod (3)) (0)).

Definition step9 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>x=y /\ guard9 x=true).

Definition back9 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>if guard9 y then Some y else None).

Lemma stage9_correct : correct box8 box9 step9 back9.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step9,back9. apply mask_correct.
Qed.

Definition forwards9 := compose box8 forwards8 step9.

Definition pull9 := bind back9 pull8.

Lemma correct9 : correct box0 box9 forwards9 pull9.
Proof. apply correct_compose; [exact correct8|exact stage9_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (-4)+(((fst x)*(-1))+((fst (snd x))*(4))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull9 y).

Theorem read_agrees_with_forward : forall y, box9 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards9 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct9. Qed.

Definition observable := (tt,(((tiles (1) (3)),((3),tt)),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (1,(3,tt)).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,tt)); (0,(1,tt)); (0,(2,tt))] = [None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case14.
Module Case15.



Section SelectedView.

Lemma view_well_formed : (0<(1) /\ (0<(3) /\ (0<(tiles (3) (2)) /\ (0<(2) /\ (0<=(0) /\ (0<=(2) /\ (0<((0)+(tiles (3) (2))+(2)) /\ (0<((2)*(1)) /\ (0<((0)+((2)*(1))+(0)) /\ (0<((0)+((0)+(tiles (3) (2))+(2))+(2)) /\ True)))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition to1 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition inv1 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>to1 x=y).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>Some (inv1 y)).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply bijection_correct.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box0 box1 to1 inv1 fst snd]; intuition.
  - intros [u0 [u1 []]] _; reflexivity.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition to2 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition inv2 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>to2 x=y).

Definition back2 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>Some (inv2 y)).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. apply bijection_correct.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 box2 to2 inv2 fst snd]; intuition.
  - intros [u0 [u1 []]] _; reflexivity.
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (tiles (3) (2)) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ True)))).

Definition separate3 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore3 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition step3 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (tiled (2))).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore3 destination3 (untile (3) (2))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (1) (fst v) /\ True))) (sx:=(within (3))) (ty:=(both (within (tiles (3) (2))) (within (2)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (3) (2)) (fst v) /\ (within (2) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition to4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd v)),((fst (snd (snd v))),((fst v),tt)))).

Definition inv4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd (snd v))),((fst v),((fst (snd v)),tt)))).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>to4 x=y).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>Some (inv4 y)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. apply bijection_correct.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 box4 to4 inv4 fst snd]; intuition.
  - intros [u0 [u1 [u2 []]]] _; reflexivity.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((0)+(tiles (3) (2))+(2)) (fst v) /\ (within (2) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore5 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (padded (0))).

Definition back5 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore5 destination5 (unpad (tiles (3) (2)) (0))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (2) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (tiles (3) (2)))) (ty:=(within ((0)+(tiles (3) (2))+(2)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * unit)%type)%type => (within ((0)+(tiles (3) (2))+(2)) (fst v) /\ (within ((2)*(1)) (fst (snd v)) /\ True))).

Definition separate6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition restore6 := (fun v : ((Z * unit)%type * (Z*Z)%type)%type => ((fst (fst v)),((fst (snd v)),((snd (snd v)),tt)))).

Definition destination6 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition step6 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate6 destination6 (merged (1))).

Definition back6 : (Z * (Z * unit)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore6 destination6 (split_index (1))).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within ((0)+(tiles (3) (2))+(2)) (fst v) /\ True))) (sx:=(both (within (2)) (within (1)))) (ty:=(within ((2)*(1)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 []] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both separate6 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box6 both destination6 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition box7 := (fun v : (Z * (Z * unit)%type)%type => (within ((0)+(tiles (3) (2))+(2)) (fst v) /\ (within ((0)+((2)*(1))+(0)) (fst (snd v)) /\ True))).

Definition separate7 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore7 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination7 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition step7 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate7 destination7 (padded (0))).

Definition back7 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore7 destination7 (unpad ((2)*(1)) (0))).

Lemma stage7_correct : correct box6 box7 step7 back7.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step7,back7. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within ((0)+(tiles (3) (2))+(2)) (fst v) /\ True))) (sx:=(within ((2)*(1)))) (ty:=(within ((0)+((2)*(1))+(0)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box6 both separate7 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box7 both destination7 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards7 := compose box6 forwards6 step7.

Definition pull7 := bind back7 pull6.

Lemma correct7 : correct box0 box7 forwards7 pull7.
Proof. apply correct_compose; [exact correct6|exact stage7_correct]. Qed.

Definition box8 := (fun v : (Z * (Z * unit)%type)%type => (within ((0)+((0)+(tiles (3) (2))+(2))+(2)) (fst v) /\ (within ((0)+((2)*(1))+(0)) (fst (snd v)) /\ True))).

Definition separate8 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition restore8 := (fun v : ((Z * unit)%type * Z)%type => ((snd v),((fst (fst v)),tt))).

Definition destination8 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition step8 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate8 destination8 (padded (0))).

Definition back8 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore8 destination8 (unpad ((0)+(tiles (3) (2))+(2)) (0))).

Lemma stage8_correct : correct box7 box8 step8 back8.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step8,back8. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within ((0)+((2)*(1))+(0)) (fst v) /\ True))) (sx:=(within ((0)+(tiles (3) (2))+(2)))) (ty:=(within ((0)+((0)+(tiles (3) (2))+(2))+(2)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box7 both separate8 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box8 both destination8 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards8 := compose box7 forwards7 step8.

Definition pull8 := bind back8 pull7.

Lemma correct8 : correct box0 box8 forwards8 pull8.
Proof. apply correct_compose; [exact correct7|exact stage8_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (-1)+(((fst x)*(4))+((fst (snd x))*(-2))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull8 y).

Theorem read_agrees_with_forward : forall y, box8 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards8 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct8. Qed.

Definition observable := (tt,((((0)+((0)+(tiles (3) (2))+(2))+(2)),(((0)+((2)*(1))+(0)),tt)),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (6,(2,tt)).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,tt)); (0,(1,tt)); (1,(0,tt)); (1,(1,tt)); (2,(0,tt)); (2,(1,tt)); (3,(0,tt)); (3,(1,tt)); (4,(0,tt)); (4,(1,tt)); (5,(0,tt)); (5,(1,tt))] = [Some (-1); Some (-3); Some (-5); None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case15.
Module Case16.



Section SelectedView.

Lemma view_well_formed : (0<(3) /\ (0<(2) /\ (0<(1) /\ (0<(tiles (2) (5)) /\ (0<(5) /\ ((-2)<>0 /\ (0<=(0)<(tiles (2) (5)) /\ (0<=(0)+(-2)*((1)-1)<(tiles (2) (5)) /\ True)))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (3) (fst v) /\ (within (2) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (3) (fst v) /\ (within (2) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition guard1 (v:(Z * (Z * (Z * unit)%type)%type)%type) := (Z.eqb (((fst v) + (16)) mod (3)) (2)).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (3) (fst v) /\ (within (tiles (2) (5)) (fst (snd v)) /\ (within (5) (fst (snd (snd v))) /\ (within (1) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition restore2 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),tt)))).

Definition destination2 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd (snd (snd v)))),tt)),((fst (snd v)),(fst (snd (snd v)))))).

Definition step2 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (tiled (5))).

Definition back2 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore2 destination2 (untile (2) (5))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (2))) (ty:=(both (within (tiles (2) (5))) (within (5)))).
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

Definition box3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (3) (fst v) /\ (within (1) (fst (snd v)) /\ (within (5) (fst (snd (snd v))) /\ (within (1) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt))),(fst (snd v)))).

Definition restore3 := (fun v : ((Z * (Z * (Z * unit)%type)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),((fst (snd (snd (fst v)))),tt))))).

Definition destination3 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt))),(fst (snd v)))).

Definition step3 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (sliced (0) (-2))).

Definition back3 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (axis_backward restore3 destination3 (unslice (0) (-2))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (3) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True))))) (sx:=(within (tiles (2) (5)))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 [u3 []]]]]; reflexivity.
  - intros [[u0 [u1 [u2 []]]] a]; reflexivity.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (4)+(((fst x)*(9))+((fst (snd x))*(-4))+((fst (snd (snd x)))*(9))).

Definition read_element (y:(Z * (Z * (Z * (Z * unit)%type)%type)%type)%type) := map_option root_element (pull3 y).

Theorem read_agrees_with_forward : forall y, box3 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards3 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct3. Qed.

Definition observable := (tt,(((3),((1),((5),((1),tt)))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (3,(1,(5,(1,tt)))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,(0,tt)))); (0,(0,(1,(0,tt)))); (0,(0,(2,(0,tt)))); (0,(0,(3,(0,tt)))); (0,(0,(4,(0,tt)))); (1,(0,(0,(0,tt)))); (1,(0,(1,(0,tt)))); (1,(0,(2,(0,tt)))); (1,(0,(3,(0,tt)))); (1,(0,(4,(0,tt)))); (2,(0,(0,(0,tt)))); (2,(0,(1,(0,tt)))); (2,(0,(2,(0,tt)))); (2,(0,(3,(0,tt)))); (2,(0,(4,(0,tt))))] = [None; None; None; None; None; Some (13); Some (9); None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case16.
Module Case17.



Section SelectedView.

Lemma view_well_formed : (0<(5) /\ (0<(1) /\ ((1)<>0 /\ (0<=(0)<(1) /\ (0<=(0)+(1)*((1)-1)<(1) /\ ((-2)<>0 /\ (0<=(0)+(-2)*((1)-1)<(1) /\ (0<(tiles (1) (5)) /\ (0<(tiles (5) (3)) /\ (0<(3) /\ (0<=(0) /\ (0<=(2) /\ (0<((0)+(tiles (5) (3))+(2)) /\ (((0)+(tiles (5) (3))+(2)) mod (2^(2))=0 /\ True)))))))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within (1) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition to1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd v)),((fst v),((fst (snd (snd v))),tt)))).

Definition inv1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd v)),((fst v),((fst (snd (snd v))),tt)))).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>to1 x=y).

Definition back1 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>Some (inv1 y)).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply bijection_correct.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box0 box1 to1 inv1 fst snd]; intuition.
  - intros [u0 [u1 [u2 []]]] _; reflexivity.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore2 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step2 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (sliced (0) (1))).

Definition back2 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore2 destination2 (unslice (0) (1))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(within (1))).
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

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (1) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True)))).

Definition separate3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore3 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step3 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate3 destination3 (sliced (0) (-2))).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore3 destination3 (unslice (0) (-2))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(within (1))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ (within (5) (fst (snd (snd v))) /\ (within (1) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore4 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination4 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt)),((fst v),(fst (snd v))))).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (tiled (5))).

Definition back4 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore4 destination4 (untile (1) (5))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within (1) (fst (snd v)) /\ True)))) (sx:=(within (1))) (ty:=(both (within (tiles (1) (5))) (within (5)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ (within (tiles (5) (3)) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ (within (1) (fst (snd (snd (snd (snd v))))) /\ True)))))).

Definition separate5 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd (snd v)))),tt))),(fst (snd (snd v))))).

Definition restore5 := (fun v : ((Z * (Z * (Z * unit)%type)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),((fst (snd (snd (fst v)))),tt))))).

Definition destination5 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd (snd (snd v))))),tt))),((fst (snd (snd v))),(fst (snd (snd (snd v))))))).

Definition step5 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (tiled (3))).

Definition back5 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (axis_backward restore5 destination5 (untile (5) (3))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True))))) (sx:=(within (5))) (ty:=(both (within (tiles (5) (3))) (within (3)))).
  - intros [u0 [u1 [u2 [u3 []]]]]; reflexivity.
  - intros [[u0 [u1 [u2 []]]] a]; reflexivity.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ (within ((0)+(tiles (5) (3))+(2)) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ (within (1) (fst (snd (snd (snd (snd v))))) /\ True)))))).

Definition separate6 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd (snd v)))),((fst (snd (snd (snd (snd v))))),tt)))),(fst (snd (snd v))))).

Definition restore6 := (fun v : ((Z * (Z * (Z * (Z * unit)%type)%type)%type)%type * Z)%type => ((fst (fst v)),((fst (snd (fst v))),((snd v),((fst (snd (snd (fst v)))),((fst (snd (snd (snd (fst v))))),tt)))))).

Definition destination6 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd v)),((fst (snd (snd (snd v)))),((fst (snd (snd (snd (snd v))))),tt)))),(fst (snd (snd v))))).

Definition step6 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> Prop := (axis_forward separate6 destination6 (padded (0))).

Definition back6 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type := (axis_backward restore6 destination6 (unpad (tiles (5) (3)) (0))).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ (within (1) (fst (snd (snd (snd v)))) /\ True)))))) (sx:=(within (tiles (5) (3)))) (ty:=(within ((0)+(tiles (5) (3))+(2)))).
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; reflexivity.
  - intros [[u0 [u1 [u2 [u3 []]]]] a]; reflexivity.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box5 both separate6 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box6 both destination6 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition box7 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ (within ((0)+(tiles (5) (3))+(2)) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ (within (1) (fst (snd (snd (snd (snd v))))) /\ True)))))).

Definition separate7 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd (snd (snd v)))),((fst (snd (snd (snd (snd v))))),tt))),((fst (snd (snd v))),(fst (snd v))))).

Definition restore7 := (fun v : ((Z * (Z * (Z * unit)%type)%type)%type * (Z*Z)%type)%type => ((fst (fst v)),((snd (snd v)),((fst (snd v)),((fst (snd (fst v))),((fst (snd (snd (fst v)))),tt)))))).

Definition destination7 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd (snd (snd v)))),((fst (snd (snd (snd (snd v))))),tt))),((fst (snd (snd v))),(fst (snd v))))).

Definition step7 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> Prop := (axis_forward separate7 destination7 (fun x y : Z*Z => snd y=snd x /\ fst y=xor_forward (2) (fst x) (snd x))).

Definition back7 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type := (axis_backward restore7 destination7 (fun y : Z*Z => Some (xor_backward (2) (fst y) (snd y),snd y))).

Lemma stage7_correct : correct box6 box7 step7 back7.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step7,back7. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (3) (fst (snd v)) /\ (within (1) (fst (snd (snd v))) /\ True))))) (sx:=(both (within ((0)+(tiles (5) (3))+(2))) (within (5)))) (ty:=(both (within ((0)+(tiles (5) (3))+(2))) (within (5)))).
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; reflexivity.
  - intros [[u0 [u1 [u2 []]]] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box6 both separate7 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box7 both destination7 fst snd]; tauto.
  - apply swizzle_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards7 := compose box6 forwards6 step7.

Definition pull7 := bind back7 pull6.

Lemma correct7 : correct box0 box7 forwards7 pull7.
Proof. apply correct_compose; [exact correct6|exact stage7_correct]. Qed.

Definition box8 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (within (tiles (1) (5)) (fst v) /\ (within (5) (fst (snd v)) /\ (within ((0)+(tiles (5) (3))+(2)) (fst (snd (snd v))) /\ (within (3) (fst (snd (snd (snd v)))) /\ (within (1) (fst (snd (snd (snd (snd v))))) /\ True)))))).

Definition guard8 (v:(Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type) := (Z.eqb (((fst v) + (17)) mod (3)) (0)).

Definition step8 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard8 x=true).

Definition back8 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type := (fun y=>if guard8 y then Some y else None).

Lemma stage8_correct : correct box7 box8 step8 back8.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step8,back8. apply mask_correct.
Qed.

Definition forwards8 := compose box7 forwards7 step8.

Definition pull8 := bind back8 pull7.

Lemma correct8 : correct box0 box8 forwards8 pull8.
Proof. apply correct_compose; [exact correct7|exact stage8_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (-1)+(((fst x)*(0))+((fst (snd x))*(-4))+((fst (snd (snd x)))*(-4))).

Definition read_element (y:(Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type) := map_option root_element (pull8 y).

Theorem read_agrees_with_forward : forall y, box8 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards8 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct8. Qed.

Definition observable := (tt,(((tiles (1) (5)),((5),(((0)+(tiles (5) (3))+(2)),((3),((1),tt))))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (1,(5,(4,(3,(1,tt))))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,(0,(0,tt))))); (0,(0,(0,(1,(0,tt))))); (0,(0,(0,(2,(0,tt))))); (0,(0,(1,(0,(0,tt))))); (0,(0,(1,(1,(0,tt))))); (0,(0,(1,(2,(0,tt))))); (0,(0,(2,(0,(0,tt))))); (0,(0,(2,(1,(0,tt))))); (0,(0,(2,(2,(0,tt))))); (0,(0,(3,(0,(0,tt))))); (0,(0,(3,(1,(0,tt))))); (0,(0,(3,(2,(0,tt))))); (0,(1,(0,(0,(0,tt))))); (0,(1,(0,(1,(0,tt))))); (0,(1,(0,(2,(0,tt))))); (0,(1,(1,(0,(0,tt))))); (0,(1,(1,(1,(0,tt))))); (0,(1,(1,(2,(0,tt))))); (0,(1,(2,(0,(0,tt))))); (0,(1,(2,(1,(0,tt))))); (0,(1,(2,(2,(0,tt))))); (0,(1,(3,(0,(0,tt))))); (0,(1,(3,(1,(0,tt))))); (0,(1,(3,(2,(0,tt))))); (0,(2,(0,(0,(0,tt))))); (0,(2,(0,(1,(0,tt))))); (0,(2,(0,(2,(0,tt))))); (0,(2,(1,(0,(0,tt))))); (0,(2,(1,(1,(0,tt))))); (0,(2,(1,(2,(0,tt))))); (0,(2,(2,(0,(0,tt))))); (0,(2,(2,(1,(0,tt))))); (0,(2,(2,(2,(0,tt))))); (0,(2,(3,(0,(0,tt))))); (0,(2,(3,(1,(0,tt))))); (0,(2,(3,(2,(0,tt))))); (0,(3,(0,(0,(0,tt))))); (0,(3,(0,(1,(0,tt))))); (0,(3,(0,(2,(0,tt))))); (0,(3,(1,(0,(0,tt))))); (0,(3,(1,(1,(0,tt))))); (0,(3,(1,(2,(0,tt))))); (0,(3,(2,(0,(0,tt))))); (0,(3,(2,(1,(0,tt))))); (0,(3,(2,(2,(0,tt))))); (0,(3,(3,(0,(0,tt))))); (0,(3,(3,(1,(0,tt))))); (0,(3,(3,(2,(0,tt))))); (0,(4,(0,(0,(0,tt))))); (0,(4,(0,(1,(0,tt))))); (0,(4,(0,(2,(0,tt))))); (0,(4,(1,(0,(0,tt))))); (0,(4,(1,(1,(0,tt))))); (0,(4,(1,(2,(0,tt))))); (0,(4,(2,(0,(0,tt))))); (0,(4,(2,(1,(0,tt))))); (0,(4,(2,(2,(0,tt))))); (0,(4,(3,(0,(0,tt))))); (0,(4,(3,(1,(0,tt))))); (0,(4,(3,(2,(0,tt)))))] = [None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case17.
Module Case18.



Section SelectedView.

Lemma view_well_formed : (0<(3) /\ (0<(2) /\ (0<(5) /\ (0<(tiles (3) (1)) /\ (0<(1) /\ (0<(tiles (1) (4)) /\ (0<(4) /\ True))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (3) (fst v) /\ (within (2) (fst (snd v)) /\ (within (5) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (within (tiles (3) (1)) (fst v) /\ (within (1) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ (within (5) (fst (snd (snd (snd v)))) /\ True))))).

Definition separate1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore1 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination1 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt)),((fst v),(fst (snd v))))).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> Prop := (axis_forward separate1 destination1 (tiled (1))).

Definition back1 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore1 destination1 (untile (3) (1))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (2) (fst v) /\ (within (5) (fst (snd v)) /\ True)))) (sx:=(within (3))) (ty:=(both (within (tiles (3) (1))) (within (1)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (within (tiles (3) (1)) (fst v) /\ (within (tiles (1) (4)) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ (within (2) (fst (snd (snd (snd v)))) /\ (within (5) (fst (snd (snd (snd (snd v))))) /\ True)))))).

Definition separate2 := (fun v : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type => (((fst v),((fst (snd (snd v))),((fst (snd (snd (snd v)))),tt))),(fst (snd v)))).

Definition restore2 := (fun v : ((Z * (Z * (Z * unit)%type)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),((fst (snd (snd (fst v)))),tt))))).

Definition destination2 := (fun v : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type => (((fst v),((fst (snd (snd (snd v)))),((fst (snd (snd (snd (snd v))))),tt))),((fst (snd v)),(fst (snd (snd v)))))).

Definition step2 : (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type -> (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> Prop := (axis_forward separate2 destination2 (tiled (4))).

Definition back2 : (Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type -> option (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type := (axis_backward restore2 destination2 (untile (1) (4))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (tiles (3) (1)) (fst v) /\ (within (2) (fst (snd v)) /\ (within (5) (fst (snd (snd v))) /\ True))))) (sx:=(within (1))) (ty:=(both (within (tiles (1) (4))) (within (4)))).
  - intros [u0 [u1 [u2 [u3 []]]]]; reflexivity.
  - intros [[u0 [u1 [u2 []]]] a]; reflexivity.
  - intros [u0 [u1 [u2 [u3 []]]]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 [u2 [u3 [u4 []]]]]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (1)+(((fst x)*(-5))+((fst (snd x))*(7))+((fst (snd (snd x)))*(2))).

Definition read_element (y:(Z * (Z * (Z * (Z * (Z * unit)%type)%type)%type)%type)%type) := map_option root_element (pull2 y).

Theorem read_agrees_with_forward : forall y, box2 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards2 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct2. Qed.

Definition observable := (tt,(((tiles (3) (1)),((tiles (1) (4)),((4),((2),((5),tt))))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (3,(1,(4,(2,(5,tt))))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,(0,(0,tt))))); (0,(0,(0,(0,(1,tt))))); (0,(0,(0,(0,(2,tt))))); (0,(0,(0,(0,(3,tt))))); (0,(0,(0,(0,(4,tt))))); (0,(0,(0,(1,(0,tt))))); (0,(0,(0,(1,(1,tt))))); (0,(0,(0,(1,(2,tt))))); (0,(0,(0,(1,(3,tt))))); (0,(0,(0,(1,(4,tt))))); (0,(0,(1,(0,(0,tt))))); (0,(0,(1,(0,(1,tt))))); (0,(0,(1,(0,(2,tt))))); (0,(0,(1,(0,(3,tt))))); (0,(0,(1,(0,(4,tt))))); (0,(0,(1,(1,(0,tt))))); (0,(0,(1,(1,(1,tt))))); (0,(0,(1,(1,(2,tt))))); (0,(0,(1,(1,(3,tt))))); (0,(0,(1,(1,(4,tt))))); (0,(0,(2,(0,(0,tt))))); (0,(0,(2,(0,(1,tt))))); (0,(0,(2,(0,(2,tt))))); (0,(0,(2,(0,(3,tt))))); (0,(0,(2,(0,(4,tt))))); (0,(0,(2,(1,(0,tt))))); (0,(0,(2,(1,(1,tt))))); (0,(0,(2,(1,(2,tt))))); (0,(0,(2,(1,(3,tt))))); (0,(0,(2,(1,(4,tt))))); (0,(0,(3,(0,(0,tt))))); (0,(0,(3,(0,(1,tt))))); (0,(0,(3,(0,(2,tt))))); (0,(0,(3,(0,(3,tt))))); (0,(0,(3,(0,(4,tt))))); (0,(0,(3,(1,(0,tt))))); (0,(0,(3,(1,(1,tt))))); (0,(0,(3,(1,(2,tt))))); (0,(0,(3,(1,(3,tt))))); (0,(0,(3,(1,(4,tt))))); (1,(0,(0,(0,(0,tt))))); (1,(0,(0,(0,(1,tt))))); (1,(0,(0,(0,(2,tt))))); (1,(0,(0,(0,(3,tt))))); (1,(0,(0,(0,(4,tt))))); (1,(0,(0,(1,(0,tt))))); (1,(0,(0,(1,(1,tt))))); (1,(0,(0,(1,(2,tt))))); (1,(0,(0,(1,(3,tt))))); (1,(0,(0,(1,(4,tt))))); (1,(0,(1,(0,(0,tt))))); (1,(0,(1,(0,(1,tt))))); (1,(0,(1,(0,(2,tt))))); (1,(0,(1,(0,(3,tt))))); (1,(0,(1,(0,(4,tt))))); (1,(0,(1,(1,(0,tt))))); (1,(0,(1,(1,(1,tt))))); (1,(0,(1,(1,(2,tt))))); (1,(0,(1,(1,(3,tt))))); (1,(0,(1,(1,(4,tt))))); (1,(0,(2,(0,(0,tt))))); (1,(0,(2,(0,(1,tt))))); (1,(0,(2,(0,(2,tt))))); (1,(0,(2,(0,(3,tt))))); (1,(0,(2,(0,(4,tt))))); (1,(0,(2,(1,(0,tt))))); (1,(0,(2,(1,(1,tt))))); (1,(0,(2,(1,(2,tt))))); (1,(0,(2,(1,(3,tt))))); (1,(0,(2,(1,(4,tt))))); (1,(0,(3,(0,(0,tt))))); (1,(0,(3,(0,(1,tt))))); (1,(0,(3,(0,(2,tt))))); (1,(0,(3,(0,(3,tt))))); (1,(0,(3,(0,(4,tt))))); (1,(0,(3,(1,(0,tt))))); (1,(0,(3,(1,(1,tt))))); (1,(0,(3,(1,(2,tt))))); (1,(0,(3,(1,(3,tt))))); (1,(0,(3,(1,(4,tt))))); (2,(0,(0,(0,(0,tt))))); (2,(0,(0,(0,(1,tt))))); (2,(0,(0,(0,(2,tt))))); (2,(0,(0,(0,(3,tt))))); (2,(0,(0,(0,(4,tt))))); (2,(0,(0,(1,(0,tt))))); (2,(0,(0,(1,(1,tt))))); (2,(0,(0,(1,(2,tt))))); (2,(0,(0,(1,(3,tt))))); (2,(0,(0,(1,(4,tt))))); (2,(0,(1,(0,(0,tt))))); (2,(0,(1,(0,(1,tt))))); (2,(0,(1,(0,(2,tt))))); (2,(0,(1,(0,(3,tt))))); (2,(0,(1,(0,(4,tt))))); (2,(0,(1,(1,(0,tt))))); (2,(0,(1,(1,(1,tt))))); (2,(0,(1,(1,(2,tt))))); (2,(0,(1,(1,(3,tt))))); (2,(0,(1,(1,(4,tt))))); (2,(0,(2,(0,(0,tt))))); (2,(0,(2,(0,(1,tt))))); (2,(0,(2,(0,(2,tt))))); (2,(0,(2,(0,(3,tt))))); (2,(0,(2,(0,(4,tt))))); (2,(0,(2,(1,(0,tt))))); (2,(0,(2,(1,(1,tt))))); (2,(0,(2,(1,(2,tt))))); (2,(0,(2,(1,(3,tt))))); (2,(0,(2,(1,(4,tt))))); (2,(0,(3,(0,(0,tt))))); (2,(0,(3,(0,(1,tt))))); (2,(0,(3,(0,(2,tt))))); (2,(0,(3,(0,(3,tt))))); (2,(0,(3,(0,(4,tt))))); (2,(0,(3,(1,(0,tt))))); (2,(0,(3,(1,(1,tt))))); (2,(0,(3,(1,(2,tt))))); (2,(0,(3,(1,(3,tt))))); (2,(0,(3,(1,(4,tt)))))] = [Some (1); Some (3); Some (5); Some (7); Some (9); Some (8); Some (10); Some (12); Some (14); Some (16); None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; Some (-4); Some (-2); Some (0); Some (2); Some (4); Some (3); Some (5); Some (7); Some (9); Some (11); None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; Some (-9); Some (-7); Some (-5); Some (-3); Some (-1); Some (-2); Some (0); Some (2); Some (4); Some (6); None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case18.
Module Case19.



Section SelectedView.

Lemma view_well_formed : (0<(4) /\ (0<=(0) /\ (0<=(1) /\ (0<((0)+(4)+(1)) /\ ((4) mod (2^(2))=0 /\ (0<(tiles (4) (2)) /\ (0<(2) /\ (0<=(2) /\ (0<((2)+((0)+(4)+(1))+(0)) /\ True))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (4) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within (4) (fst v) /\ (within (4) (fst (snd v)) /\ True))).

Definition guard1 (v:(Z * (Z * unit)%type)%type) := (Z.eqb (((fst v) + (19)) mod (3)) (2)).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * unit)%type)%type => (within ((0)+(4)+(1)) (fst v) /\ (within (4) (fst (snd v)) /\ True))).

Definition separate2 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition restore2 := (fun v : ((Z * unit)%type * Z)%type => ((snd v),((fst (fst v)),tt))).

Definition destination2 := (fun v : (Z * (Z * unit)%type)%type => (((fst (snd v)),tt),(fst v))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate2 destination2 (padded (0))).

Definition back2 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore2 destination2 (unpad (4) (0))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (4) (fst v) /\ True))) (sx:=(within (4))) (ty:=(within ((0)+(4)+(1)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * unit)%type)%type => (within ((0)+(4)+(1)) (fst v) /\ (within (4) (fst (snd v)) /\ True))).

Definition separate3 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst (snd v)),(fst v)))).

Definition restore3 := (fun v : (unit * (Z*Z)%type)%type => ((snd (snd v)),((fst (snd v)),tt))).

Definition destination3 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst (snd v)),(fst v)))).

Definition step3 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate3 destination3 (fun x y : Z*Z => snd y=snd x /\ fst y=xor_forward (2) (fst x) (snd x))).

Definition back3 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore3 destination3 (fun y : Z*Z => Some (xor_backward (2) (fst y) (snd y),snd y))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(both (within (4)) (within ((0)+(4)+(1))))) (ty:=(both (within (4)) (within ((0)+(4)+(1))))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[] [a b]]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply swizzle_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((0)+(4)+(1)) (fst v) /\ (within (tiles (4) (2)) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ True)))).

Definition separate4 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition restore4 := (fun v : ((Z * unit)%type * Z)%type => ((fst (fst v)),((snd v),tt))).

Definition destination4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition step4 : (Z * (Z * unit)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate4 destination4 (tiled (2))).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore4 destination4 (untile (4) (2))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within ((0)+(4)+(1)) (fst v) /\ True))) (sx:=(within (4))) (ty:=(both (within (tiles (4) (2))) (within (2)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[u0 []] a]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply tile_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within ((2)+((0)+(4)+(1))+(0)) (fst v) /\ (within (tiles (4) (2)) (fst (snd v)) /\ (within (2) (fst (snd (snd v))) /\ True)))).

Definition separate5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition restore5 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((snd v),((fst (fst v)),((fst (snd (fst v))),tt)))).

Definition destination5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst (snd v)),((fst (snd (snd v))),tt)),(fst v))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (padded (2))).

Definition back5 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore5 destination5 (unpad ((0)+(4)+(1)) (2))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (tiles (4) (2)) (fst v) /\ (within (2) (fst (snd v)) /\ True)))) (sx:=(within ((0)+(4)+(1)))) (ty:=(within ((2)+((0)+(4)+(1))+(0)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (2)+(((fst x)*(2))+((fst (snd x))*(1))).

Definition read_element (y:(Z * (Z * (Z * unit)%type)%type)%type) := map_option root_element (pull5 y).

Theorem read_agrees_with_forward : forall y, box5 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards5 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct5. Qed.

Definition observable := (tt,((((2)+((0)+(4)+(1))+(0)),((tiles (4) (2)),((2),tt))),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (7,(2,(2,tt))).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,(0,tt))); (0,(0,(1,tt))); (0,(1,(0,tt))); (0,(1,(1,tt))); (1,(0,(0,tt))); (1,(0,(1,tt))); (1,(1,(0,tt))); (1,(1,(1,tt))); (2,(0,(0,tt))); (2,(0,(1,tt))); (2,(1,(0,tt))); (2,(1,(1,tt))); (3,(0,(0,tt))); (3,(0,(1,tt))); (3,(1,(0,tt))); (3,(1,(1,tt))); (4,(0,(0,tt))); (4,(0,(1,tt))); (4,(1,(0,tt))); (4,(1,(1,tt))); (5,(0,(0,tt))); (5,(0,(1,tt))); (5,(1,(0,tt))); (5,(1,(1,tt))); (6,(0,(0,tt))); (6,(0,(1,tt))); (6,(1,(0,tt))); (6,(1,(1,tt)))] = [None; None; None; None; None; None; None; None; None; None; None; None; Some (5); Some (4); Some (7); Some (6); None; None; None; None; None; None; None; None; None; None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case19.
Module Case20.



Section SelectedView.

Lemma view_well_formed : (0<(1) /\ (0<(2) /\ (0<((1)*(2)) /\ (0<=(1) /\ (0<((1)+((1)*(2))+(1)) /\ True))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within (1) (fst v) /\ (within (2) (fst (snd v)) /\ True))).

Definition to1 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition inv1 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>to1 x=y).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>Some (inv1 y)).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply bijection_correct.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box0 box1 to1 inv1 fst snd]; intuition.
  - intros [u0 [u1 []]] _; reflexivity.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within ((1)*(2)) (fst v) /\ True)).

Definition separate2 := (fun v : (Z * (Z * unit)%type)%type => (tt,((fst v),(fst (snd v))))).

Definition restore2 := (fun v : (unit * (Z*Z)%type)%type => ((fst (snd v)),((snd (snd v)),tt))).

Definition destination2 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * unit)%type -> Prop := (axis_forward separate2 destination2 (merged (2))).

Definition back2 : (Z * unit)%type -> option (Z * (Z * unit)%type)%type := (axis_backward restore2 destination2 (split_index (2))).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(both (within (1)) (within (2)))) (ty:=(within ((1)*(2)))).
  - intros [u0 [u1 []]]; reflexivity.
  - intros [[] [a b]]; reflexivity.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 both separate2 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both destination2 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * unit)%type => (within ((1)+((1)*(2))+(1)) (fst v) /\ True)).

Definition separate3 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore3 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination3 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step3 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate3 destination3 (padded (1))).

Definition back3 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore3 destination3 (unpad ((1)*(2)) (1))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((1)*(2)))) (ty:=(within ((1)+((1)*(2))+(1)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * unit)%type => (within ((1)+((1)*(2))+(1)) (fst v) /\ True)).

Definition guard4 (v:(Z * unit)%type) := (Z.eqb (((fst v) + (20)) mod (3)) (0)).

Definition step4 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>x=y /\ guard4 x=true).

Definition back4 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>if guard4 y then Some y else None).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. apply mask_correct.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (-4)+(((fst x)*(8))+((fst (snd x))*(-1))).

Definition read_element (y:(Z * unit)%type) := map_option root_element (pull4 y).

Theorem read_agrees_with_forward : forall y, box4 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards4 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct4. Qed.

Definition observable := (tt,((((1)+((1)*(2))+(1)),tt),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (4,tt).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,tt); (1,tt); (2,tt); (3,tt)] = [None; Some (-4); None; None].

Proof. vm_compute; reflexivity. Qed.
End Case20.
Module Case21.



Section SelectedView.

Lemma view_well_formed : (0<(2) /\ (0<=(2) /\ (0<((2)+(2)+(2)) /\ ((-3)<>0 /\ (0<=(5)<((2)+(2)+(2)) /\ (0<=(5)+(-3)*((2)-1)<((2)+(2)+(2)) /\ ((1)<>0 /\ (0<(1) /\ (0<=(1)<(2) /\ (0<=(1)+(1)*((1)-1)<(2) /\ True)))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * unit)%type => (within (2) (fst v) /\ True)).

Definition forwards0 (x y:(Z * unit)%type) := x=y.

Definition pull0 (y:(Z * unit)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * unit)%type => (within ((2)+(2)+(2)) (fst v) /\ True)).

Definition separate1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore1 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination1 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step1 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate1 destination1 (padded (2))).

Definition back1 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore1 destination1 (unpad (2) (2))).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (2))) (ty:=(within ((2)+(2)+(2)))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box0 both separate1 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box1 both destination1 fst snd]; tauto.
  - apply pad_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * unit)%type => (within ((2)+(2)+(2)) (fst v) /\ True)).

Definition to2 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition inv2 := (fun v : (Z * unit)%type => ((fst v),tt)).

Definition step2 : (Z * unit)%type -> (Z * unit)%type -> Prop := (fun x y=>to2 x=y).

Definition back2 : (Z * unit)%type -> option (Z * unit)%type := (fun y=>Some (inv2 y)).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. apply bijection_correct.
  - intros [u0 []]; cbv beta iota zeta delta [box1 box2 to2 inv2 fst snd]; intuition.
  - intros [u0 []] _; reflexivity.
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * unit)%type => (within (2) (fst v) /\ True)).

Definition separate3 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore3 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination3 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step3 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate3 destination3 (sliced (5) (-3))).

Definition back3 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore3 destination3 (unslice (5) (-3))).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within ((2)+(2)+(2)))) (ty:=(within (2))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box2 both separate3 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box3 both destination3 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * unit)%type => (within (1) (fst v) /\ True)).

Definition separate4 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition restore4 := (fun v : (unit * Z)%type => ((snd v),tt)).

Definition destination4 := (fun v : (Z * unit)%type => (tt,(fst v))).

Definition step4 : (Z * unit)%type -> (Z * unit)%type -> Prop := (axis_forward separate4 destination4 (sliced (1) (1))).

Definition back4 : (Z * unit)%type -> option (Z * unit)%type := (axis_backward restore4 destination4 (unslice (1) (1))).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. eapply correct_axis with (context:=(fun v : unit => True)) (sx:=(within (2))) (ty:=(within (1))).
  - intros [u0 []]; reflexivity.
  - intros [[] a]; reflexivity.
  - intros [u0 []]; cbv beta iota zeta delta [box3 both separate4 fst snd]; tauto.
  - intros [u0 []]; cbv beta iota zeta delta [box4 both destination4 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition root_element (x:(Z * unit)%type) := (5)+(((fst x)*(4))).

Definition read_element (y:(Z * unit)%type) := map_option root_element (pull4 y).

Theorem read_agrees_with_forward : forall y, box4 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards4 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct4. Qed.

Definition observable := (tt,(((1),tt),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (1,tt).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,tt)] = [Some (5)].

Proof. vm_compute; reflexivity. Qed.
End Case21.
Module Case22.



Section SelectedView.

Lemma view_well_formed : (0<(5) /\ (0<(3) /\ (0<(4) /\ ((2)<>0 /\ (0<(2) /\ (0<=(0)<(4) /\ (0<=(0)+(2)*((2)-1)<(4) /\ ((2) mod (2^(1))=0 /\ (0<((2)*(3)) /\ True))))))))).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within (3) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ True)))).

Definition forwards0 (x y:(Z * (Z * (Z * unit)%type)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * (Z * unit)%type)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within (3) (fst (snd v)) /\ (within (4) (fst (snd (snd v))) /\ True)))).

Definition guard1 (v:(Z * (Z * (Z * unit)%type)%type)%type) := (Z.eqb (((fst (snd v)) + (22)) mod (3)) (2)).

Definition step1 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>x=y /\ guard1 x=true).

Definition back1 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>if guard1 y then Some y else None).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply mask_correct.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (3) (fst v) /\ (within (4) (fst (snd v)) /\ (within (5) (fst (snd (snd v))) /\ True)))).

Definition to2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd v)),((fst (snd (snd v))),((fst v),tt)))).

Definition inv2 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd (snd v))),((fst v),((fst (snd v)),tt)))).

Definition step2 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>to2 x=y).

Definition back2 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>Some (inv2 y)).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. apply bijection_correct.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box1 box2 to2 inv2 fst snd]; intuition.
  - intros [u0 [u1 [u2 []]]] _; reflexivity.
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (4) (fst v) /\ (within (5) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition to3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd v)),((fst (snd (snd v))),((fst v),tt)))).

Definition inv3 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd (snd v))),((fst v),((fst (snd v)),tt)))).

Definition step3 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>to3 x=y).

Definition back3 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>Some (inv3 y)).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. apply bijection_correct.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box2 box3 to3 inv3 fst snd]; intuition.
  - intros [u0 [u1 [u2 []]]] _; reflexivity.
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition box4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within (4) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition to4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd v)),((fst v),((fst (snd (snd v))),tt)))).

Definition inv4 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => ((fst (snd v)),((fst v),((fst (snd (snd v))),tt)))).

Definition step4 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (fun x y=>to4 x=y).

Definition back4 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (fun y=>Some (inv4 y)).

Lemma stage4_correct : correct box3 box4 step4 back4.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step4,back4. apply bijection_correct.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box3 box4 to4 inv4 fst snd]; intuition.
  - intros [u0 [u1 [u2 []]]] _; reflexivity.
Qed.

Definition forwards4 := compose box3 forwards3 step4.

Definition pull4 := bind back4 pull3.

Lemma correct4 : correct box0 box4 forwards4 pull4.
Proof. apply correct_compose; [exact correct3|exact stage4_correct]. Qed.

Definition box5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within (2) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition restore5 := (fun v : ((Z * (Z * unit)%type)%type * Z)%type => ((fst (fst v)),((snd v),((fst (snd (fst v))),tt)))).

Definition destination5 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),((fst (snd (snd v))),tt)),(fst (snd v)))).

Definition step5 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate5 destination5 (sliced (0) (2))).

Definition back5 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore5 destination5 (unslice (0) (2))).

Lemma stage5_correct : correct box4 box5 step5 back5.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step5,back5. eapply correct_axis with (context:=(fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within (3) (fst (snd v)) /\ True)))) (sx:=(within (4))) (ty:=(within (2))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 [u1 []]] a]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box4 both separate5 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both destination5 fst snd]; tauto.
  - apply slice_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards5 := compose box4 forwards4 step5.

Definition pull5 := bind back5 pull4.

Lemma correct5 : correct box0 box5 forwards5 pull5.
Proof. apply correct_compose; [exact correct4|exact stage5_correct]. Qed.

Definition box6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (within (5) (fst v) /\ (within (2) (fst (snd v)) /\ (within (3) (fst (snd (snd v))) /\ True)))).

Definition separate6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition restore6 := (fun v : ((Z * unit)%type * (Z*Z)%type)%type => ((fst (fst v)),((fst (snd v)),((snd (snd v)),tt)))).

Definition destination6 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition step6 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * (Z * unit)%type)%type)%type -> Prop := (axis_forward separate6 destination6 (fun x y : Z*Z => snd y=snd x /\ fst y=xor_forward (1) (fst x) (snd x))).

Definition back6 : (Z * (Z * (Z * unit)%type)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore6 destination6 (fun y : Z*Z => Some (xor_backward (1) (fst y) (snd y),snd y))).

Lemma stage6_correct : correct box5 box6 step6 back6.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step6,back6. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (5) (fst v) /\ True))) (sx:=(both (within (2)) (within (3)))) (ty:=(both (within (2)) (within (3)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 []] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box5 both separate6 fst snd]; tauto.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box6 both destination6 fst snd]; tauto.
  - apply swizzle_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards6 := compose box5 forwards5 step6.

Definition pull6 := bind back6 pull5.

Lemma correct6 : correct box0 box6 forwards6 pull6.
Proof. apply correct_compose; [exact correct5|exact stage6_correct]. Qed.

Definition box7 := (fun v : (Z * (Z * unit)%type)%type => (within (5) (fst v) /\ (within ((2)*(3)) (fst (snd v)) /\ True))).

Definition separate7 := (fun v : (Z * (Z * (Z * unit)%type)%type)%type => (((fst v),tt),((fst (snd v)),(fst (snd (snd v)))))).

Definition restore7 := (fun v : ((Z * unit)%type * (Z*Z)%type)%type => ((fst (fst v)),((fst (snd v)),((snd (snd v)),tt)))).

Definition destination7 := (fun v : (Z * (Z * unit)%type)%type => (((fst v),tt),(fst (snd v)))).

Definition step7 : (Z * (Z * (Z * unit)%type)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (axis_forward separate7 destination7 (merged (3))).

Definition back7 : (Z * (Z * unit)%type)%type -> option (Z * (Z * (Z * unit)%type)%type)%type := (axis_backward restore7 destination7 (split_index (3))).

Lemma stage7_correct : correct box6 box7 step7 back7.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step7,back7. eapply correct_axis with (context:=(fun v : (Z * unit)%type => (within (5) (fst v) /\ True))) (sx:=(both (within (2)) (within (3)))) (ty:=(within ((2)*(3)))).
  - intros [u0 [u1 [u2 []]]]; reflexivity.
  - intros [[u0 []] [a b]]; reflexivity.
  - intros [u0 [u1 [u2 []]]]; cbv beta iota zeta delta [box6 both separate7 fst snd]; tauto.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box7 both destination7 fst snd]; tauto.
  - apply merge_correct; unfold within,tiles in *; first [solve [nia] | solve [cbn; lia]].
Qed.

Definition forwards7 := compose box6 forwards6 step7.

Definition pull7 := bind back7 pull6.

Lemma correct7 : correct box0 box7 forwards7 pull7.
Proof. apply correct_compose; [exact correct6|exact stage7_correct]. Qed.

Definition root_element (x:(Z * (Z * (Z * unit)%type)%type)%type) := (3)+(((fst x)*(2))+((fst (snd x))*(3))+((fst (snd (snd x)))*(0))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull7 y).

Theorem read_agrees_with_forward : forall y, box7 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards7 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct7. Qed.

Definition observable := (tt,(((5),(((2)*(3)),tt)),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (5,(6,tt)).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,tt)); (0,(1,tt)); (0,(2,tt)); (0,(3,tt)); (0,(4,tt)); (0,(5,tt)); (1,(0,tt)); (1,(1,tt)); (1,(2,tt)); (1,(3,tt)); (1,(4,tt)); (1,(5,tt)); (2,(0,tt)); (2,(1,tt)); (2,(2,tt)); (2,(3,tt)); (2,(4,tt)); (2,(5,tt)); (3,(0,tt)); (3,(1,tt)); (3,(2,tt)); (3,(3,tt)); (3,(4,tt)); (3,(5,tt)); (4,(0,tt)); (4,(1,tt)); (4,(2,tt)); (4,(3,tt)); (4,(4,tt)); (4,(5,tt))] = [None; Some (6); None; None; Some (6); None; None; Some (8); None; None; Some (8); None; None; Some (10); None; None; Some (10); None; None; Some (12); None; None; Some (12); None; None; Some (14); None; None; Some (14); None].

Proof. vm_compute; reflexivity. Qed.
End Case22.
Module Case23.



Section SelectedView.

Lemma view_well_formed : (0<(3) /\ True).
Proof. repeat split; first [reflexivity | solve [repeat apply tiles_positive; nia] | nia]. Qed.

Definition box0 := (fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition forwards0 (x y:(Z * (Z * unit)%type)%type) := x=y.

Definition pull0 (y:(Z * (Z * unit)%type)%type) := Some y.

Lemma correct0 : correct box0 box0 forwards0 pull0. Proof. apply correct_identity. Qed.

Definition box1 := (fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition to1 := (fun v : (Z * (Z * unit)%type)%type => ((fst (snd v)),((fst v),tt))).

Definition inv1 := (fun v : (Z * (Z * unit)%type)%type => ((fst (snd v)),((fst v),tt))).

Definition step1 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>to1 x=y).

Definition back1 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>Some (inv1 y)).

Lemma stage1_correct : correct box0 box1 step1 back1.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step1,back1. apply bijection_correct.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box0 box1 to1 inv1 fst snd]; intuition.
  - intros [u0 [u1 []]] _; reflexivity.
Qed.

Definition forwards1 := compose box0 forwards0 step1.

Definition pull1 := bind back1 pull0.

Lemma correct1 : correct box0 box1 forwards1 pull1.
Proof. apply correct_compose; [exact correct0|exact stage1_correct]. Qed.

Definition box2 := (fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition to2 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition inv2 := (fun v : (Z * (Z * unit)%type)%type => ((fst v),((fst (snd v)),tt))).

Definition step2 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>to2 x=y).

Definition back2 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>Some (inv2 y)).

Lemma stage2_correct : correct box1 box2 step2 back2.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step2,back2. apply bijection_correct.
  - intros [u0 [u1 []]]; cbv beta iota zeta delta [box1 box2 to2 inv2 fst snd]; intuition.
  - intros [u0 [u1 []]] _; reflexivity.
Qed.

Definition forwards2 := compose box1 forwards1 step2.

Definition pull2 := bind back2 pull1.

Lemma correct2 : correct box0 box2 forwards2 pull2.
Proof. apply correct_compose; [exact correct1|exact stage2_correct]. Qed.

Definition box3 := (fun v : (Z * (Z * unit)%type)%type => (within (3) (fst v) /\ (within (3) (fst (snd v)) /\ True))).

Definition guard3 (v:(Z * (Z * unit)%type)%type) := (Z.eqb (((fst v) + (23)) mod (3)) (0)).

Definition step3 : (Z * (Z * unit)%type)%type -> (Z * (Z * unit)%type)%type -> Prop := (fun x y=>x=y /\ guard3 x=true).

Definition back3 : (Z * (Z * unit)%type)%type -> option (Z * (Z * unit)%type)%type := (fun y=>if guard3 y then Some y else None).

Lemma stage3_correct : correct box2 box3 step3 back3.
Proof. pose proof view_well_formed as WF. repeat match type of WF with _ /\ _ => destruct WF as [? WF] end. unfold step3,back3. apply mask_correct.
Qed.

Definition forwards3 := compose box2 forwards2 step3.

Definition pull3 := bind back3 pull2.

Lemma correct3 : correct box0 box3 forwards3 pull3.
Proof. apply correct_compose; [exact correct2|exact stage3_correct]. Qed.

Definition root_element (x:(Z * (Z * unit)%type)%type) := (-5)+(((fst x)*(0))+((fst (snd x))*(7))).

Definition read_element (y:(Z * (Z * unit)%type)%type) := map_option root_element (pull3 y).

Theorem read_agrees_with_forward : forall y, box3 y -> forall addr,
  read_element y=Some addr <-> exists x, box0 x /\ forwards3 x y /\ root_element x=addr.

Proof. apply observed_exact. exact correct3. Qed.

Definition observable := (tt,(((3),((3),tt)),read_element)).

End SelectedView.



Example shape_sample0 : fst (snd (observable )) = (3,(3,tt)).

Proof. vm_compute; reflexivity. Qed.

Example read_sample0 : List.map (snd (snd (observable ))) [(0,(0,tt)); (0,(1,tt)); (0,(2,tt)); (1,(0,tt)); (1,(1,tt)); (1,(2,tt)); (2,(0,tt)); (2,(1,tt)); (2,(2,tt))] = [None; None; None; Some (2); Some (2); Some (2); None; None; None].

Proof. vm_compute; reflexivity. Qed.
End Case23.