From Coq Require Import ZArith Lia.
Open Scope Z_scope.

Definition u64 (n:Z) := n mod 18446744073709551616.
Definition row_offset r pitch col := u64 (4 * u64 (u64 (r*pitch)+col)).
Definition capacity height pitch := u64 (u64 (4*height) * pitch).

(* The verifier checks these scalar conditions and equality to row_offset
   and capacity as 64-bit formulas, under each actual PTX path predicate. *)
Theorem contiguous_row_span : forall height pitch r col words,
  1 <= height <= 8192 -> 1 <= pitch <= 8192 ->
  0 <= r < height -> 1 <= words <= 4 ->
  0 <= col <= pitch-words ->
  row_offset r pitch col = 4*(r*pitch+col) /\
  capacity height pitch = 4*height*pitch /\
  0 <= row_offset r pitch col /\
  row_offset r pitch col + 4*words <= capacity height pitch.
Proof.
  intros h p r c n Hh Hp Hr Hn Hc.
  assert (Hrow : 0 <= r*p <= (h-1)*p) by nia.
  assert (Hcap : 0 <= h*p <= 8192*8192) by nia.
  unfold row_offset,capacity,u64.
  rewrite (Z.mod_small (r*p) _) by nia.
  rewrite (Z.mod_small (r*p+c) _) by nia.
  rewrite (Z.mod_small (4*h) _) by nia.
  repeat rewrite Z.mod_small by nia.
  repeat split; nia.
Qed.

(* An exact grid with a positive unsigned extent reaches each coordinate once.
   Inactive lanes in a partial last tile are still represented by execution. *)
Theorem grid_lane_unique : forall n block i,
  0<n -> 0<block -> 0<=i<n ->
  exists b t, 0<=b<(n+block-1)/block /\ 0<=t<block /\ i=b*block+t /\
    forall b' t', 0<=t'<block -> i=b'*block+t' -> b'=b /\ t'=t.
Proof.
  intros n block i Hn Hb Hi. exists (i/block),(i mod block).
  pose proof (Z.mod_pos_bound i block Hb) as Hm.
  pose proof (Z.div_mod i block ltac:(lia)) as Hd.
  assert (Hblocks : i/block < (n+block-1)/block).
  { apply Z.lt_le_trans with (m:=i/block+1); [lia|].
    apply Z.div_le_lower_bound; nia. }
  split; [split; [apply Z.div_pos; lia|exact Hblocks]|].
  split; [exact Hm|]. split; [nia|].
  intros b t Ht E. subst i.
  rewrite Z.add_comm, Z.div_add, Z.mod_add by lia.
  rewrite Z.div_small, Z.mod_small by lia. lia.
Qed.

Print Assumptions contiguous_row_span.
Print Assumptions grid_lane_unique.
