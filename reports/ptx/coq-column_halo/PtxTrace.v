From Coq Require Import ZArith Bool Lia List.
From LayoutLab Require Import Guarded.
Import ListNotations.
Open Scope Z_scope.

(* A per-thread model of the exact PTX subset used by the four entries.
   Memory is word-addressed by byte offset. Its interpretation requires aligned
   accesses, independently checked for every event. Each load/store transaction
   keeps all its scalar lanes in address order. *)
Inductive bank := Source | Destination.
Definition same_bank (a b:bank) :=
  match a,b with Source,Source | Destination,Destination => true | _,_ => false end.
Inductive cell := Unset | Word (z:Z) | Pred (p:bool) | Ptr (b:bank) (global:bool) (off:Z).
Definition file := nat -> cell.
Definition memory := bank -> Z -> Z.
Definition assign (reg:file) (n:nat) (v:cell) : file := fun k=>if Nat.eqb k n then v else reg k.
Definition u32 (z:Z) := z mod 4294967296.
Definition u64w (z:Z) := z mod 18446744073709551616.
Definition s32 (z:Z) := (z+2147483648) mod 4294967296-2147483648.
Inductive operand := Register (n:nat) | Immediate (z:Z).
Definition value (norm:Z->Z) (rf:file) (a:operand) :=
  match a with Register n=>rf n | Immediate z=>Word (norm z) end.

Inductive binary := Add32 | Sub32 | Add64 | WideMul32 | And32 | Xor32 | ShiftL64 | ShiftR32.
Definition binop op a b :=
  match op,a,b with
  | Add32,Word x,Word y=>Word (u32 (x+y))
  | Sub32,Word x,Word y=>Word (u32 (x-y))
  | Add64,Word x,Word y=>Word (u64w (x+y))
  | Add64,Ptr base glob off,Word delta
  | Add64,Word delta,Ptr base glob off=>Ptr base glob (u64w (off+delta))
  | WideMul32,Word x,Word y=>Word (u64w (x*y))
  | And32,Word x,Word y=>Word (u32 (Z.land x y))
  | Xor32,Word x,Word y=>Word (u32 (Z.lxor x y))
  | ShiftL64,Word x,Word y=>Word (u64w (Z.shiftl x (u32 y)))
  | ShiftR32,Word x,Word y=>Word (Z.shiftr x (u32 y))
  | _,_,_=>Unset end.

Inductive comparison := UnsignedGE | SignedGT.
Definition cmp op x y :=
  match x,y with Word a,Word b=>Pred (match op with
      UnsignedGE=>b <=? a | SignedGT=>s32 b <? s32 a end)
  | _,_=>Unset end.
Inductive calculation :=
| Input (n:nat)
| Constant32 (z:Z)
| ConvertGlobal (n:nat)
| WidenU32 (n:nat)
| Arithmetic (op:binary) (x y:operand)
| Mad32 (x y z:nat)
| Compare (op:comparison) (x y:nat)
| PredOr (x y:nat).

Definition calculate (args rf:file) term :=
  match term with
  | Input n=>args n
  | Constant32 z=>Word (u32 z)
  | ConvertGlobal n=>match rf n with Ptr b false z=>Ptr b true z | _=>Unset end
  | WidenU32 n=>match rf n with Word z=>Word (u64w (u32 z)) | _=>Unset end
  | Arithmetic op x y=>let norm:=match op with Add64 | ShiftL64=>u64w | _=>u32 end in
      binop op (value norm rf x) (value norm rf y)
  | Mad32 x y z=>match rf x,rf y,rf z with
      Word a,Word b,Word c=>Word (u32 (a*b+c)) | _,_,_=>Unset end
  | Compare op x y=>cmp op (rf x) (rf y)
  | PredOr x y=>match rf x,rf y with Pred a,Pred b=>Pred (a || b) | _,_=>Unset end
  end.

Inductive event := Read (src:bank) (byte:Z) (words:list Z)
                 | Write (dst:bank) (byte:Z) (words:list Z).
Inductive instruction :=
| SetReg (n:nat) (term:calculation)
| Load (dst:list nat) (ptr:nat)
| Store (ptr:nat) (src:list nat)
| Branch (p:nat) (destination:nat)
| Return.

Definition read_word (mem:memory) (b:bank) off := u32 (mem b off).
Fixpoint fetch_words (mem:memory) (b:bank) (off:Z) (n:nat) :=
  match n with O=>[] | S k=>read_word mem b off::fetch_words mem b (u64w (off+4)) k end.
Fixpoint put_words (mem:memory) b off (words:list Z) : memory :=
  match words with []=>mem | w::ws=>
    let next := fun b' a=>if same_bank b' b && Z.eqb a off then w else mem b' a in
    put_words next b (u64w (off+4)) ws end.
Fixpoint write_regs rf (names:list nat) (words:list Z) :=
  match names,words with n::ns,w::ws=>write_regs (assign rf n (Word w)) ns ws | _,_=>rf end.
Fixpoint read_regs (rf:file) (names:list nat) : option (list Z) :=
  match names with []=>Some [] | n::ns=>match rf n,read_regs rf ns with
    Word w,Some ws=>Some (w::ws) | _,_=>None end end.

Fixpoint run (fuel:nat) (code:list instruction) (pc:nat) (args rf:file)
             (mem:memory) (events:list event) : option (list event) :=
  match fuel with O=>None | S rest=>
    match nth_error code pc with
    | Some (SetReg n term)=>
        match calculate args rf term with
        | Unset=>None | v=>run rest code (S pc) args (assign rf n v) mem events end
    | Some (Branch p dest)=>match rf p with
        | Pred b=>if b then run rest code dest args rf mem events
                  else run rest code (S pc) args rf mem events
        | _=>None end
    | Some (Load dst p)=>match rf p with
        | Ptr b true off=>let ws:=fetch_words mem b off (length dst) in
          run rest code (S pc) args (write_regs rf dst ws) mem (Read b off ws::events)
        | _=>None end
    | Some (Store p src)=>match rf p,read_regs rf src with
        | Ptr b true off,Some ws=>
          run rest code (S pc) args rf (put_words mem b off ws) (Write b off ws::events)
        | _,_=>None end
    | Some Return=>Some (rev events)
    | None=>None end end.

Definition execute code args mem := run (length code) code O args (fun _=>Unset) mem [].
Definition arguments (rows cols pitch bx by_ tx ty:Z) : file := fun n=>
  match n with
  | 0%nat=>Ptr Source false 0 | 1%nat=>Ptr Destination false 0
  | 2%nat=>Word rows | 3%nat=>Word cols | 4%nat=>Word pitch
  | 5%nat=>Word bx | 6%nat=>Word by_ | 7%nat=>Word tx | 8%nat=>Word ty
  | 9%nat=>Word 32 | 10%nat=>Word 4 | _=>Unset end.

Definition transfer (mem:memory) count src dst :=
  let data:=fetch_words mem Source src count in
  [Read Source src data; Write Destination dst data].
Definition halo_write dst := [Write Destination dst [2779096485]].

Ltac expose_ptx program :=
  cbv beta iota zeta delta [program execute run nth_error calculate arguments value binop cmp
    assign Nat.eqb length write_regs read_regs rev app fetch_words transfer halo_write].

Lemma u32_small : forall x, 0<=x<4294967296 -> u32 x=x.
Proof. intros x H; unfold u32; now apply Z.mod_small. Qed.
Lemma u64w_small : forall x, 0<=x<18446744073709551616 -> u64w x=x.
Proof. intros x H; unfold u64w; now apply Z.mod_small. Qed.
Lemma s32_small : forall x, -2147483648<=x<2147483648 -> s32 x=x.
Proof. intros x H; unfold s32; rewrite Z.mod_small by lia; lia. Qed.
Lemma collapse_add32 : forall x y, u32 (u32 x+y)=u32 (x+y).
Proof. intros; unfold u32. apply Z.add_mod_idemp_l; lia. Qed.
Lemma signed_wrap32 : forall x, s32 (u32 x)=s32 x.
Proof. intros; unfold s32,u32. rewrite Z.add_mod_idemp_l by lia; reflexivity. Qed.
Lemma shift_by_two : forall z, Z.shiftl z 2=z*4.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia; reflexivity. Qed.
Lemma shift_by_four : forall z, Z.shiftl z 4=z*16.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia; reflexivity. Qed.
Lemma divide_by_four : forall z, Z.shiftr z 2=z/4.
Proof. intros. rewrite Z.shiftr_div_pow2 by lia; reflexivity. Qed.

Lemma collapse_right32 : forall x y, u32 (x+u32 y)=u32 (x+y).
Proof. intros; unfold u32; apply Z.add_mod_idemp_r; lia. Qed.
Lemma double_u32 : forall x, u32 (u32 x)=u32 x.
Proof. intros; unfold u32; apply Z.mod_mod; lia. Qed.
Lemma double_u64w : forall x, u64w (u64w x)=u64w x.
Proof. intros; unfold u64w; apply Z.mod_mod; lia. Qed.
Lemma land_seven : forall x, Z.land x 7=x mod 8.
Proof. intros x; change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity. Qed.
Lemma xor_field_bound : forall c r, 0<=c<8192 -> 0<=Z.lxor (r mod 8) c<8192.
Proof.
  intros c r Hc. rewrite Z.lxor_comm.
  change (within 8192 (xor_forward 3 c r)).
  apply xor_within_blocks; [lia|reflexivity|exact Hc].
Qed.

Lemma u32_neg_one : u32 (-1)=4294967295. Proof. reflexivity. Qed.

Ltac reduce_arithmetic :=
  repeat first [
    progress rewrite ?Z.add_0_l, ?collapse_add32, ?collapse_right32, ?signed_wrap32, ?double_u32, ?double_u64w, ?land_seven, ?u32_neg_one, ?shift_by_two, ?shift_by_four, ?divide_by_four
  | multimatch goal with
    | |- context [u32 ?a] => rewrite (u32_small a) by nia
    | |- context [u64w ?a] => rewrite (u64w_small a) by nia
    | |- context [s32 ?a] => rewrite (s32_small a) by nia
    end].

Ltac unpack_guards :=
  repeat match goal with
  | H: (_ <? _)=true |- _ => apply Z.ltb_lt in H
  | H: (_ <? _)=false |- _ => apply Z.ltb_ge in H
  | H: (_ <=? _)=true |- _ => apply Z.leb_le in H
  | H: (_ <=? _)=false |- _ => apply Z.leb_gt in H
  end.

Ltac finish_layout :=
  reduce_arithmetic;
  repeat match goal with
  | |- context [(?a <? ?b)] => destruct (a <? b) eqn:?; cbn [andb orb]; unpack_guards; try lia
  | |- context [(?a <=? ?b)] => destruct (a <=? b) eqn:?; cbn [andb orb]; unpack_guards; try lia
  end;
  repeat first [solve [reflexivity | ring | nia] | progress f_equal].
