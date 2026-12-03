From Coq Require Import ZArith List Bool Lia.
From LayoutLab Require Import Piecewise PlanePacking.
Import ListNotations. Open Scope Z_scope.
Definition samples := [Obs (0) (0) (0) 481%nat;
Obs (0) (1) (1) 97%nat;
Obs (0) (2) (2) 9%nat;
Obs (0) (6) (6) 18%nat;
Obs (1) (0) (16) 29%nat;
Obs (1) (1) (15) 14%nat;
Obs (1) (2) (18) 5%nat;
Obs (1) (3) (17) 10%nat;
Obs (1) (4) (20) 39%nat;
Obs (1) (5) (19) 33%nat;
Obs (1) (7) (21) 12%nat;
Obs (1) (9) (23) 37%nat;
Obs (1) (10) (26) 66%nat;
Obs (1) (11) (25) 42%nat;
Obs (1) (12) (28) 37%nat;
Obs (2) (0) (32) 10%nat;
Obs (2) (1) (33) 14%nat;
Obs (2) (2) (30) 1%nat;
Obs (2) (3) (31) 12%nat;
Obs (2) (4) (36) 3%nat;
Obs (2) (5) (37) 9%nat;
Obs (2) (6) (34) 14%nat;
Obs (2) (7) (35) 18%nat;
Obs (2) (11) (39) 2%nat;
Obs (2) (13) (45) 21%nat;
Obs (3) (1) (47) 54%nat;
Obs (3) (2) (46) 12%nat;
Obs (3) (3) (45) 11%nat;
Obs (3) (5) (51) 11%nat;
Obs (3) (6) (50) 35%nat;
Obs (3) (7) (49) 24%nat;
Obs (3) (9) (55) 46%nat;
Obs (3) (10) (54) 20%nat;
Obs (3) (11) (53) 19%nat;
Obs (3) (13) (59) 53%nat;
Obs (3) (14) (58) 13%nat;
Obs (4) (0) (60) 39%nat;
Obs (4) (1) (61) 36%nat;
Obs (4) (2) (62) 18%nat;
Obs (4) (4) (64) 20%nat;
Obs (4) (6) (66) 33%nat;
Obs (5) (2) (78) 15%nat;
Obs (5) (3) (77) 9%nat;
Obs (5) (6) (82) 22%nat;
Obs (5) (7) (81) 18%nat;
Obs (5) (8) (84) 38%nat;
Obs (5) (9) (83) 14%nat;
Obs (5) (10) (86) 11%nat;
Obs (5) (11) (85) 7%nat;
Obs (5) (12) (88) 5%nat;
Obs (6) (0) (92) 37%nat;
Obs (6) (1) (93) 25%nat;
Obs (6) (4) (96) 6%nat;
Obs (6) (5) (97) 1%nat;
Obs (6) (6) (94) 7%nat;
Obs (6) (9) (101) 7%nat;
Obs (6) (11) (99) 17%nat;
Obs (6) (13) (105) 37%nat;
Obs (7) (0) (108) 446%nat;
Obs (7) (1) (107) 93%nat;
Obs (7) (2) (106) 48%nat;
Obs (7) (3) (105) 34%nat;
Obs (7) (5) (111) 39%nat;
Obs (7) (7) (109) 445%nat;
Obs (7) (9) (115) 57%nat;
Obs (7) (11) (113) 83%nat;
Obs (7) (12) (120) 74%nat;
Obs (7) (13) (119) 95%nat;
Obs (7) (14) (118) 452%nat;
Obs (8) (0) (120) 22%nat;
Obs (8) (1) (121) 54%nat;
Obs (8) (2) (122) 19%nat;
Obs (8) (3) (123) 14%nat;
Obs (8) (4) (124) 22%nat;
Obs (8) (5) (125) 10%nat;
Obs (8) (6) (126) 32%nat;
Obs (9) (0) (136) 19%nat;
Obs (9) (2) (138) 11%nat;
Obs (9) (3) (137) 10%nat;
Obs (9) (4) (140) 11%nat;
Obs (9) (5) (139) 36%nat;
Obs (9) (6) (142) 3%nat;
Obs (9) (7) (141) 43%nat;
Obs (9) (9) (143) 46%nat;
Obs (9) (10) (146) 35%nat;
Obs (9) (12) (148) 20%nat;
Obs (9) (13) (147) 13%nat;
Obs (10) (0) (152) 41%nat;
Obs (10) (1) (153) 10%nat;
Obs (10) (2) (150) 47%nat;
Obs (10) (3) (151) 39%nat;
Obs (10) (5) (157) 23%nat;
Obs (10) (6) (154) 42%nat;
Obs (10) (7) (155) 20%nat;
Obs (10) (9) (161) 26%nat;
Obs (10) (11) (159) 33%nat;
Obs (10) (13) (165) 54%nat;
Obs (11) (0) (168) 8%nat;
Obs (11) (1) (167) 7%nat;
Obs (11) (2) (166) 7%nat;
Obs (11) (3) (165) 25%nat;
Obs (11) (4) (172) 5%nat;
Obs (11) (5) (171) 38%nat;
Obs (11) (7) (169) 33%nat;
Obs (11) (8) (176) 15%nat;
Obs (11) (9) (175) 17%nat;
Obs (11) (11) (173) 40%nat;
Obs (11) (12) (180) 22%nat;
Obs (11) (13) (179) 32%nat;
Obs (11) (14) (178) 5%nat;
Obs (12) (0) (180) 31%nat;
Obs (12) (1) (181) 12%nat;
Obs (12) (2) (182) 26%nat;
Obs (12) (3) (183) 5%nat;
Obs (12) (5) (185) 3%nat;
Obs (13) (0) (196) 8%nat;
Obs (13) (1) (195) 8%nat;
Obs (13) (2) (198) 6%nat;
Obs (13) (3) (197) 21%nat;
Obs (13) (4) (200) 31%nat;
Obs (13) (5) (199) 9%nat;
Obs (13) (6) (202) 12%nat;
Obs (13) (7) (201) 3%nat;
Obs (13) (9) (203) 1%nat;
Obs (13) (10) (206) 36%nat;
Obs (13) (11) (205) 9%nat;
Obs (13) (13) (207) 12%nat;
Obs (14) (0) (212) 485%nat;
Obs (14) (1) (213) 37%nat;
Obs (14) (2) (210) 20%nat;
Obs (14) (3) (211) 74%nat;
Obs (14) (4) (216) 2%nat;
Obs (14) (5) (217) 9%nat;
Obs (14) (6) (214) 31%nat;
Obs (14) (7) (215) 452%nat;
Obs (14) (11) (219) 36%nat;
Obs (14) (13) (225) 104%nat].
Lemma observed : forallb (valid 2 15 15 15) samples=true.
Proof. vm_compute. reflexivity. Qed.
Lemma modular_cap : cap_ok 7 1003%nat samples=true.
Proof. vm_compute. reflexivity. Qed.
Lemma measured_total : total samples=6111%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem minimum_from_observations : forall pitch height width fs,
  15<=height -> 15<=width -> pointwise_covers 2 pitch height width fs ->
  (7<=length fs)%nat.
Proof.
  intros pitch height width fs H W Cover.
  pose proof (restrict_and_change_pitch 2 pitch 15 height width 15 15 fs H W Cover) as Small.
  pose proof (packing_lower 7 1003%nat samples 2 15 15 15 _ ltac:(lia) observed modular_cap Small) as L.
  rewrite measured_total,length_map in L.
  destruct (le_dec 7 (length fs)); [assumption|].
  assert (N:(length fs<=6)%nat) by lia.
  apply (Nat.mul_le_mono_r _ _ 1003) in N.
  assert (Gap:(6*1003<6111)%nat) by (vm_compute; repeat constructor).
  exfalso. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Gap (Nat.le_trans _ _ _ L N))).
Qed.
Print Assumptions minimum_from_observations.
