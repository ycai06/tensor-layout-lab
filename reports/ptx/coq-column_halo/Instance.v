From Coq Require Import ZArith Bool Lia List.
From LayoutLab Require Import PtxTrace.
Import ListNotations.
Open Scope Z_scope.

Definition code : list instruction := [
  SetReg 21 (Input 0);
  SetReg 22 (Input 1);
  SetReg 12 (Input 2);
  SetReg 10 (Input 3);
  SetReg 11 (Input 4);
  SetReg 13 (Input 5);
  SetReg 14 (Input 9);
  SetReg 15 (Input 7);
  SetReg 6 (Mad32 13 14 15);
  SetReg 16 (Input 6);
  SetReg 17 (Input 10);
  SetReg 18 (Input 8);
  SetReg 7 (Mad32 16 17 18);
  SetReg 1 (Compare UnsignedGE 7 12);
  SetReg 8 (Arithmetic Add32 (Register 10) (Immediate (2)%Z));
  SetReg 2 (Compare UnsignedGE 6 8);
  SetReg 3 (PredOr 1 2);
  Branch 3 36;
  SetReg 9 (Arithmetic Add32 (Register 6) (Immediate (-1)%Z));
  SetReg 4 (Compare UnsignedGE 9 10);
  SetReg 19 (Constant32 (-1515870811)%Z);
  Branch 4 29;
  SetReg 23 (Arithmetic WideMul32 (Register 11) (Register 7));
  SetReg 24 (WidenU32 9);
  SetReg 25 (Arithmetic Add64 (Register 23) (Register 24));
  SetReg 26 (ConvertGlobal 21);
  SetReg 27 (Arithmetic ShiftL64 (Register 25) (Immediate (2)%Z));
  SetReg 28 (Arithmetic Add64 (Register 26) (Register 27));
  Load [19%nat] 28;
  SetReg 29 (Arithmetic WideMul32 (Register 8) (Register 7));
  SetReg 30 (WidenU32 6);
  SetReg 31 (Arithmetic Add64 (Register 29) (Register 30));
  SetReg 32 (ConvertGlobal 22);
  SetReg 33 (Arithmetic ShiftL64 (Register 31) (Immediate (2)%Z));
  SetReg 34 (Arithmetic Add64 (Register 32) (Register 33));
  Store 34 [19%nat];
  Return].

Theorem compiled_reads : forall rows cols pitch bx by_ tx ty mem,
  1<=rows<=4096 -> 1<=cols<=4096 -> cols<=pitch<=8192 ->
  0<=bx<256 -> 0<=by_<1024 -> 0<=tx<32 -> 0<=ty<4 -> 
  let r:=by_*4+ty in let c:=bx*32+tx in
  execute code (arguments rows cols pitch bx by_ tx ty) mem = Some (if (r <? rows) && (c <? cols+2) then if (1 <=? c) && (c <=? cols) then transfer mem 1 (4*(r*pitch+c-1)) (4*(r*(cols+2)+c)) else halo_write (4*(r*(cols+2)+c)) else []).
Proof.
  intros rows cols pitch bx by_ tx ty mem Hrows Hcols Hpitch Hbx Hby Htx Hty.
  
  cbv zeta.
  expose_ptx code.
  remember (by_*4+ty) as r eqn:Er.
  remember (bx*32+tx) as c eqn:Ec0.
  assert (Hr:0<=r<4096) by lia. assert (Hc:0<=c<8192) by lia.
  clear Er Ec0 Hbx Hby Htx Hty bx by_ tx ty.
  change (u32 (-1515870811)) with 2779096485. destruct (Z.eq_dec c 0) as [Hcz|Hcz]; [subst c|].
  all: finish_layout.
Qed.
Print Assumptions compiled_reads.

Definition reversed_transfer (mem:memory) count src dst :=
  let ws:=fetch_words mem Source src count in [Read Source src ws;Write Destination dst (rev ws)].
Example concrete_control_differs :
  let rows := (6)%Z in
  let cols := (31)%Z in
  let pitch := (48)%Z in
  let r:=(3)%Z in let c:=(32)%Z in
  let mem:memory := fun _ byte => byte/4 in
  execute code (arguments 6 31 48 1 0 0 3) mem <> Some (if (r <? rows) && (c <? cols+2) then if (1 <=? c) && (c <=? cols) then transfer mem 1 (4*(r*pitch+c-1)) (4*(r*(cols+2)+c)) else [Write Destination (4*(r*(cols+2)+c)) [0]] else []).
Proof. vm_compute; discriminate. Qed.
Print Assumptions concrete_control_differs.
