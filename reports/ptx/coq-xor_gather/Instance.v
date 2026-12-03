From Coq Require Import ZArith Bool Lia List.
From LayoutLab Require Import PtxTrace.
Import ListNotations.
Open Scope Z_scope.

Definition code : list instruction := [
  SetReg 20 (Input 0);
  SetReg 21 (Input 1);
  SetReg 9 (Input 2);
  SetReg 7 (Input 3);
  SetReg 8 (Input 4);
  SetReg 10 (Input 5);
  SetReg 11 (Input 9);
  SetReg 12 (Input 7);
  SetReg 5 (Mad32 10 11 12);
  SetReg 13 (Input 6);
  SetReg 14 (Input 10);
  SetReg 15 (Input 8);
  SetReg 6 (Mad32 13 14 15);
  SetReg 1 (Compare UnsignedGE 6 9);
  SetReg 2 (Compare UnsignedGE 5 7);
  SetReg 3 (PredOr 1 2);
  Branch 3 33;
  SetReg 22 (ConvertGlobal 20);
  SetReg 23 (ConvertGlobal 21);
  SetReg 24 (Arithmetic WideMul32 (Register 8) (Register 6));
  SetReg 16 (Arithmetic And32 (Register 6) (Immediate (7)%Z));
  SetReg 17 (Arithmetic Xor32 (Register 16) (Register 5));
  SetReg 25 (WidenU32 17);
  SetReg 26 (Arithmetic Add64 (Register 24) (Register 25));
  SetReg 27 (Arithmetic ShiftL64 (Register 26) (Immediate (2)%Z));
  SetReg 28 (Arithmetic Add64 (Register 22) (Register 27));
  Load [18%nat] 28;
  SetReg 29 (Arithmetic WideMul32 (Register 7) (Register 6));
  SetReg 30 (WidenU32 5);
  SetReg 31 (Arithmetic Add64 (Register 29) (Register 30));
  SetReg 32 (Arithmetic ShiftL64 (Register 31) (Immediate (2)%Z));
  SetReg 33 (Arithmetic Add64 (Register 23) (Register 32));
  Store 33 [18%nat];
  Return].

Theorem compiled_reads : forall rows cols pitch bx by_ tx ty mem,
  1<=rows<=4096 -> 1<=cols<=4096 -> cols<=pitch<=8192 ->
  0<=bx<256 -> 0<=by_<1024 -> 0<=tx<32 -> 0<=ty<4 -> 
  let r:=by_*4+ty in let c:=bx*32+tx in
  execute code (arguments rows cols pitch bx by_ tx ty) mem = Some (if (r <? rows) && (c <? cols) then transfer mem 1 (4*(r*pitch+Z.lxor c (r mod 8))) (4*(r*cols+c)) else []).
Proof.
  intros rows cols pitch bx by_ tx ty mem Hrows Hcols Hpitch Hbx Hby Htx Hty.
  
  cbv zeta.
  expose_ptx code.
  remember (by_*4+ty) as r eqn:Er.
  remember (bx*32+tx) as c eqn:Ec0.
  assert (Hr:0<=r<4096) by lia. assert (Hc:0<=c<8192) by lia.
  clear Er Ec0 Hbx Hby Htx Hty bx by_ tx ty.
  pose proof (Z.mod_pos_bound r 8 ltac:(lia)) as Hmod. pose proof (xor_field_bound c r Hc) as Hxor. rewrite (Z.lxor_comm c (r mod 8)).
  all: finish_layout.
Qed.
Print Assumptions compiled_reads.

Definition reversed_transfer (mem:memory) count src dst :=
  let ws:=fetch_words mem Source src count in [Read Source src ws;Write Destination dst (rev ws)].
Example concrete_control_differs :
  let rows := (2)%Z in
  let cols := (10)%Z in
  let pitch := (24)%Z in
  let r:=(1)%Z in let c:=(1)%Z in
  let mem:memory := fun _ byte => byte/4 in
  execute code (arguments 2 10 24 0 0 1 1) mem <> Some (if (r <? rows) && (c <? cols) then transfer mem 1 (4*(r*pitch+c)) (4*(r*cols+c)) else []).
Proof. vm_compute; discriminate. Qed.
Print Assumptions concrete_control_differs.
