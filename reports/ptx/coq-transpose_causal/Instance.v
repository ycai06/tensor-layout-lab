From Coq Require Import ZArith Bool Lia List.
From LayoutLab Require Import PtxTrace.
Import ListNotations.
Open Scope Z_scope.

Definition code : list instruction := [
  SetReg 21 (Input 0);
  SetReg 22 (Input 1);
  SetReg 8 (Input 2);
  SetReg 9 (Input 3);
  SetReg 10 (Input 4);
  SetReg 11 (Input 5);
  SetReg 12 (Input 9);
  SetReg 13 (Input 7);
  SetReg 6 (Mad32 11 12 13);
  SetReg 14 (Input 6);
  SetReg 15 (Input 10);
  SetReg 16 (Input 8);
  SetReg 7 (Mad32 14 15 16);
  SetReg 1 (Compare UnsignedGE 7 8);
  SetReg 2 (Compare UnsignedGE 6 9);
  SetReg 3 (PredOr 1 2);
  Branch 3 35;
  SetReg 17 (Arithmetic Sub32 (Register 7) (Register 8));
  SetReg 18 (Arithmetic Add32 (Register 17) (Register 9));
  SetReg 4 (Compare SignedGT 6 18);
  Branch 4 35;
  SetReg 23 (WidenU32 7);
  SetReg 24 (Arithmetic WideMul32 (Register 10) (Register 7));
  SetReg 25 (WidenU32 6);
  SetReg 26 (Arithmetic Add64 (Register 24) (Register 25));
  SetReg 27 (ConvertGlobal 21);
  SetReg 28 (Arithmetic ShiftL64 (Register 26) (Immediate (2)%Z));
  SetReg 29 (Arithmetic Add64 (Register 27) (Register 28));
  Load [19%nat] 29;
  SetReg 30 (Arithmetic WideMul32 (Register 8) (Register 6));
  SetReg 31 (Arithmetic Add64 (Register 30) (Register 23));
  SetReg 32 (ConvertGlobal 22);
  SetReg 33 (Arithmetic ShiftL64 (Register 31) (Immediate (2)%Z));
  SetReg 34 (Arithmetic Add64 (Register 32) (Register 33));
  Store 34 [19%nat];
  Return].

Theorem compiled_reads : forall rows cols pitch bx by_ tx ty mem,
  1<=rows<=4096 -> 1<=cols<=4096 -> cols<=pitch<=8192 ->
  0<=bx<256 -> 0<=by_<1024 -> 0<=tx<32 -> 0<=ty<4 -> 
  let r:=by_*4+ty in let c:=bx*32+tx in
  execute code (arguments rows cols pitch bx by_ tx ty) mem = Some (if (r <? rows) && (c <? cols) && (c+rows <=? r+cols) then transfer mem 1 (4*(r*pitch+c)) (4*(c*rows+r)) else []).
Proof.
  intros rows cols pitch bx by_ tx ty mem Hrows Hcols Hpitch Hbx Hby Htx Hty.
  
  cbv zeta.
  expose_ptx code.
  remember (by_*4+ty) as r eqn:Er.
  remember (bx*32+tx) as c eqn:Ec0.
  assert (Hr:0<=r<4096) by lia. assert (Hc:0<=c<8192) by lia.
  clear Er Ec0 Hbx Hby Htx Hty bx by_ tx ty.
  
  all: finish_layout.
Qed.
Print Assumptions compiled_reads.

Definition reversed_transfer (mem:memory) count src dst :=
  let ws:=fetch_words mem Source src count in [Read Source src ws;Write Destination dst (rev ws)].
Example concrete_control_differs :
  let rows := (9)%Z in
  let cols := (30)%Z in
  let pitch := (36)%Z in
  let r:=(8)%Z in let c:=(28)%Z in
  let mem:memory := fun _ byte => byte/4 in
  execute code (arguments 9 30 36 0 2 28 0) mem <> Some (if (r <? rows) && (c <? cols) && (c <=? r) then transfer mem 1 (4*(r*pitch+c)) (4*(c*rows+r)) else []).
Proof. vm_compute; discriminate. Qed.
Print Assumptions concrete_control_differs.
