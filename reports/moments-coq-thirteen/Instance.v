From Coq Require Import ZArith List Lia.
From LayoutLab Require Import Piecewise PlanePacking PlaneMoments.
Import ListNotations. Open Scope Z_scope.
Definition observations := [Point (0) (0) (0) (-41139728);
Point (0) (1) (1) (259898688);
Point (0) (2) (2) (-858406080);
Point (0) (3) (3) (1612338560);
Point (0) (4) (4) (-1665798960);
Point (0) (5) (5) (878340288);
Point (0) (6) (6) (-185451168);
Point (1) (0) (1) (16018884);
Point (1) (1) (0) (11694879);
Point (1) (2) (3) (-54365640);
Point (1) (3) (2) (-45931515);
Point (1) (4) (5) (64183560);
Point (1) (5) (4) (64698270);
Point (1) (6) (7) (-29499120);
Point (1) (7) (6) (-42465150);
Point (1) (8) (9) (2629620);
Point (1) (9) (8) (14800275);
Point (1) (10) (11) (1388856);
Point (1) (11) (10) (-2440599);
Point (2) (0) (2) (-12699708);
Point (2) (1) (3) (20902120);
Point (2) (2) (0) (-2189292);
Point (2) (3) (1) (4743040);
Point (2) (4) (6) (-20597920);
Point (2) (5) (7) (13142808);
Point (2) (6) (4) (-578200);
Point (2) (7) (5) (-3765888);
Point (2) (8) (10) (-898500);
Point (2) (10) (8) (1639140);
Point (3) (0) (3) (204960);
Point (3) (1) (2) (793800);
Point (3) (2) (1) (-220500);
Point (3) (3) (0) (-423850);
Point (3) (4) (7) (-629580);
Point (3) (5) (6) (-1764000);
Point (3) (6) (5) (231000);
Point (3) (7) (4) (716100);
Point (3) (8) (11) (577080);
Point (3) (9) (10) (491400);
Point (3) (10) (9) (-489300);
Point (3) (11) (8) (-261450);
Point (3) (12) (15) (-121660);
Point (4) (0) (0) (29683920);
Point (4) (1) (1) (-224780640);
Point (4) (2) (2) (498960000);
Point (4) (3) (3) (-431024160);
Point (4) (4) (4) (127177680);
Point (5) (0) (1) (7280560);
Point (5) (1) (0) (5328400);
Point (5) (2) (3) (-28544880);
Point (5) (3) (2) (-22688400);
Point (5) (4) (5) (30846480);
Point (5) (5) (4) (24788400);
Point (5) (6) (7) (-8842960);
Point (5) (7) (6) (-6689200);
Point (6) (0) (2) (-744240);
Point (6) (1) (3) (1975680);
Point (6) (2) (0) (-1839096);
Point (6) (3) (1) (5242440);
Point (6) (4) (6) (-902160);
Point (6) (6) (4) (-7957320);
Point (6) (7) (5) (4883256);
Point (7) (0) (3) (-115920);
Point (7) (1) (2) (330750);
Point (7) (2) (1) (-277200);
Point (7) (3) (0) (-136080);
Point (7) (4) (7) (31920);
Point (7) (5) (6) (-2232300);
Point (7) (6) (5) (-1117200);
Point (7) (7) (4) (52080);
Point (7) (9) (10) (507150);
Point (8) (0) (0) (1428000);
Point (9) (0) (1) (-1226400);
Point (9) (1) (0) (-1192800);
Point (9) (2) (3) (1260000);
Point (9) (3) (2) (1226400);
Point (10) (0) (2) (252000);
Point (10) (2) (0) (252000);
Point (11) (0) (3) (-18480);
Point (11) (1) (2) (-330960);
Point (11) (2) (1) (-330960);
Point (11) (3) (0) (-18480);
Point (12) (0) (0) (207200)].
Lemma observed : forallb (lies_on 2 0 13 13) observations=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero_moments : low_check observations 6%nat=true.
Proof. vm_compute. reflexivity. Qed.
Lemma leading : moment observations 0 0 6 []<>0.
Proof. vm_compute. discriminate. Qed.
Theorem lower_from_interpolation : forall pitch H W fs,
  13<=H -> 13<=W -> pointwise_covers 2 pitch H W fs -> (6<length fs)%nat.
Proof.
  intros pitch H W fs HH WW Cover.
  pose proof (restrict_and_change_pitch 2 pitch 0 H W 13 13 fs HH WW Cover) as Small.
  pose proof (not_k_planes 6 observations 2 0 13 13 _ observed zero_moments leading Small) as L.
  now rewrite length_map in L.
Qed.
Print Assumptions lower_from_interpolation.
