From Coq Require Import ZArith Bool Lia List.
From LayoutLab Require Import PtxTrace.
Import ListNotations.
Open Scope Z_scope.

Definition code : list instruction := [
  SetReg 23 (Input 0);
  SetReg 24 (Input 1);
  SetReg 9 (Input 2);
  SetReg 10 (Input 3);
  SetReg 8 (Input 4);
  SetReg 11 (Input 5);
  SetReg 12 (Input 9);
  SetReg 13 (Input 7);
  SetReg 5 (Mad32 11 12 13);
  SetReg 14 (Input 6);
  SetReg 15 (Input 10);
  SetReg 16 (Input 8);
  SetReg 6 (Mad32 14 15 16);
  SetReg 1 (Compare UnsignedGE 6 9);
  SetReg 7 (Arithmetic ShiftR32 (Register 10) (Immediate (2)%Z));
  SetReg 2 (Compare UnsignedGE 5 7);
  SetReg 3 (PredOr 1 2);
  Branch 3 32;
  SetReg 25 (ConvertGlobal 23);
  SetReg 26 (ConvertGlobal 24);
  SetReg 27 (Arithmetic WideMul32 (Register 7) (Register 6));
  SetReg 28 (WidenU32 5);
  SetReg 29 (Arithmetic Add64 (Register 27) (Register 28));
  SetReg 30 (Arithmetic ShiftL64 (Register 29) (Immediate (4)%Z));
  SetReg 31 (Arithmetic Add64 (Register 26) (Register 30));
  SetReg 17 (Arithmetic ShiftR32 (Register 8) (Immediate (2)%Z));
  SetReg 32 (Arithmetic WideMul32 (Register 17) (Register 6));
  SetReg 33 (Arithmetic Add64 (Register 32) (Register 28));
  SetReg 34 (Arithmetic ShiftL64 (Register 33) (Immediate (4)%Z));
  SetReg 35 (Arithmetic Add64 (Register 25) (Register 34));
  Load [18%nat;19%nat;20%nat;21%nat] 35;
  Store 31 [18%nat;19%nat;20%nat;21%nat];
  Return].

Theorem compiled_reads : forall rows cols pitch bx by_ tx ty mem,
  1<=rows<=4096 -> 1<=cols<=4096 -> cols<=pitch<=8192 ->
  0<=bx<256 -> 0<=by_<1024 -> 0<=tx<32 -> 0<=ty<4 -> pitch mod 4=0 -> cols mod 4=0 -> 
  let r:=by_*4+ty in let c:=bx*32+tx in
  execute code (arguments rows cols pitch bx by_ tx ty) mem = Some (if (r <? rows) && (c <? cols/4) then transfer mem 4 (4*(r*pitch+4*c)) (4*(r*cols+4*c)) else []).
Proof.
  intros rows cols pitch bx by_ tx ty mem Hrows Hcols Hpitch Hbx Hby Htx Hty.
  intros Hpitch4 Hcols4.
  cbv zeta.
  expose_ptx code.
  remember (by_*4+ty) as r eqn:Er.
  remember (bx*32+tx) as c eqn:Ec0.
  assert (Hr:0<=r<4096) by lia. assert (Hc:0<=c<8192) by lia.
  clear Er Ec0 Hbx Hby Htx Hty bx by_ tx ty.
  pose proof (Z.div_mod pitch 4 ltac:(lia)) as Ep. pose proof (Z.div_mod cols 4 ltac:(lia)) as Ec. rewrite Hpitch4 in Ep. rewrite Hcols4 in Ec. assert (0<=pitch/4<=2048) by lia. assert (0<=cols/4<=1024) by lia.
  all: finish_layout.
Qed.
Print Assumptions compiled_reads.

Definition reversed_transfer (mem:memory) count src dst :=
  let ws:=fetch_words mem Source src count in [Read Source src ws;Write Destination dst (rev ws)].
Example concrete_control_differs :
  let rows := (3)%Z in
  let cols := (20)%Z in
  let pitch := (24)%Z in
  let r:=(2)%Z in let c:=(3)%Z in
  let mem:memory := fun _ byte => byte/4 in
  execute code (arguments 3 20 24 0 0 3 2) mem <> Some (if (r <? rows) && (c <? cols/4) then reversed_transfer mem 4 (4*(r*pitch+4*c)) (4*(r*cols+4*c)) else []).
Proof. vm_compute; discriminate. Qed.
Print Assumptions concrete_control_differs.
