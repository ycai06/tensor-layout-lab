From Coq Require Import ZArith Lia.
Open Scope Z_scope.

Definition owns (pitch words row group byte:Z) :=
  4*(row*pitch+words*group) <= byte < 4*(row*pitch+words*group+words).
Definition inside (height pitch words row group:Z) :=
  0<=row<height /\ 0<=group /\ words*group+words<=pitch.

Theorem same_byte_same_owner : forall height pitch words r g s k byte,
  0<pitch -> 0<words -> inside height pitch words r g -> inside height pitch words s k ->
  owns pitch words r g byte -> owns pitch words s k byte -> r=s /\ g=k.
Proof.
  unfold inside,owns. intros h p w r g s k b Hp Hw [Hr [Hg Hgp]] [Hs [Hk Hkp]] Br Bs.
  assert (r=s).
  { destruct (Z.lt_trichotomy r s) as [Hlt|[Heq|Hgt]]; try assumption.
    - assert ((r+1)*p <= s*p) by (apply Z.mul_le_mono_nonneg_r; lia). nia.
    - assert ((s+1)*p <= r*p) by (apply Z.mul_le_mono_nonneg_r; lia). nia. }
  subst s. split; [reflexivity|].
  destruct (Z.lt_trichotomy g k) as [Hlt|[Heq|Hgt]]; try assumption.
  - assert (w*(g+1)<=w*k) by (apply Z.mul_le_mono_nonneg_l; lia). nia.
  - assert (w*(k+1)<=w*g) by (apply Z.mul_le_mono_nonneg_l; lia). nia.
Qed.

Theorem each_dense_byte_has_group : forall height pitch words byte,
  0<height -> 0<pitch -> 0<words -> pitch mod words=0 ->
  0<=byte<4*height*pitch ->
  exists row group, inside height pitch words row group /\ owns pitch words row group byte.
Proof.
  intros h p w b Hh Hp Hw Hdiv Hb.
  set (cell:=b/4). set (r:=cell/p). set (c:=cell mod p).
  set (g:=c/w). set (lane:=c mod w).
  assert (0<=cell<h*p) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]).
  assert (0<=r<h) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]).
  assert (0<=c<p) by (apply Z.mod_pos_bound; lia).
  assert (0<=lane<w) by (apply Z.mod_pos_bound; lia).
  assert (0<=g) by (apply Z.div_pos; lia).
  pose proof (Z.div_mod p w ltac:(lia)) as Ewidth. rewrite Hdiv in Ewidth.
  pose proof (Z.div_mod c w ltac:(lia)) as Egroup. fold g lane in Egroup.
  pose proof (Z.div_mod cell p ltac:(lia)) as Erow. fold r c in Erow.
  pose proof (Z.div_mod b 4 ltac:(lia)) as Ebyte. fold cell in Ebyte.
  pose proof (Z.mod_pos_bound b 4 ltac:(lia)).
  assert (g<p/w) by (unfold g; apply Z.div_lt_upper_bound; nia).
  assert (w*(g+1)<=w*(p/w)) by (apply Z.mul_le_mono_nonneg_l; lia).
  exists r,g. unfold inside,owns. repeat split; nia.
Qed.
Print Assumptions same_byte_same_owner.
Print Assumptions each_dense_byte_has_group.
