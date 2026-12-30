Require Import inversion.
Require Import exchange.
Require Import patterns.
Require Import exchange.
Require Import weakening_imp.

(** cut_imp.v
  - Author : Hyungchul Park
    
  see cut_top.v and cut_disj.v
*)

Theorem cut_imp :
  forall (A1 A2:formula),
    (forall n m : nat,
         (forall (f : frame) (g l : context) (C : formula),
          seqle n f g l A1 -> seqle m f g (A1 :: l) C -> seq f g l C) /\
         (forall (f : frame) (g l : context) (C : formula),
          seqle n (l :: f) g [] A1 -> seqle m f (A1 :: g) l C -> seq f g l C) /\
         (forall (f : frame) (g l p : context) (C : formula),
          seqle n (l :: f) g p A1 ->
          seqle m ((A1 :: p) :: f) g l C -> seq (p :: f) g l C)) ->
    (forall n m : nat,
         (forall (f : frame) (g l : context) (C : formula),
          seqle n f g l A2 -> seqle m f g (A2 :: l) C -> seq f g l C) /\
         (forall (f : frame) (g l : context) (C : formula),
          seqle n (l :: f) g [] A2 -> seqle m f (A2 :: g) l C -> seq f g l C) /\
         (forall (f : frame) (g l p : context) (C : formula),
          seqle n (l :: f) g p A2 ->
          seqle m ((A2 :: p) :: f) g l C -> seq (p :: f) g l C)) ->
   (forall n m : nat,
   (forall (f : frame) (g l : context) (C : formula),
    seqle n f g l (f_imp A1 A2) ->
    seqle m f g (f_imp A1 A2 :: l) C -> seq f g l C) /\
   (forall (f : frame) (g l : context) (C : formula),
    seqle n (l :: f) g [] (f_imp A1 A2) ->
    seqle m f (f_imp A1 A2 :: g) l C -> seq f g l C) /\
   (forall (f : frame) (g l p : context) (C : formula),
    seqle n (l :: f) g p (f_imp A1 A2) ->
    seqle m ((f_imp A1 A2 :: p) :: f) g l C -> seq (p :: f) g l C)).
Proof.
(* Rocq 9: the destructured induction hypothesis names its size argument m. *)

intros A1 A2 IHA1 IHA2.

induction n.

SCase "m=0".
intro m.
repeat split; intros.

SSCase "cut1".
inversion H; subst;
contradict_plus_eq_O;
try contradict_list_nil;
repeat list_eq_mismatch_analysis;
try try_seq.

SSCase "cut2".
inversion H; subst;
contradict_plus_eq_O;
try contradict_list_nil;
repeat list_eq_mismatch_analysis;
try try_seq.

SSCase "cut3".
inversion H; subst;
contradict_plus_eq_O;
try contradict_list_nil;
repeat list_eq_mismatch_analysis;
try try_seq.

SCase "n=S n".

induction m.
SSCase "m=0".
repeat split; intros.

SSSCase "cut1".
inversion H0; subst;
contradict_plus_eq_O;
try contradict_list_nil;
repeat list_eq_mismatch_analysis;
try try_seq.

SSSCase "cut2".
inversion H0; subst;
contradict_plus_eq_O;
try contradict_list_nil;
repeat list_eq_mismatch_analysis;
try try_seq.

SSSCase "cut3".
inversion H0; subst;
contradict_plus_eq_O;
try contradict_list_nil;
repeat list_eq_mismatch_analysis;
try try_seq.

SSCase "m=S m".

destruct_cut_IH.
destruct IHm as [IHm1 [IHm2 IHm3]].

repeat split; intros.

SSSCase "cut1".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3].

SSSSCase "imp_r".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall1 IHm1 IHm2 IHm3].

SSSSSCase "imp_l1".

assert (seq f g l2 A).
eapply IHm1; auto.
apply_seqle_le_struct H4.
apply_seq_seqle H3.

destruct (IHA1 x n0) as [IHAA1 [IHAA2 IHAA3]].
assert (seq f g l2 B).
eapply IHAA1; auto.

apply_seq_seqle H5.
destruct (IHA2 x0 n2) as [IHBB1 [IHBB2 IHBB3]].
eapply IHBB1; auto.

SSSCase "cut2".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall1 IHm1 IHm2 IHm3].

SSSSCase "imp_l2a".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3].

SSSSSCase "disj_l2a".
assert (seq f (g1 ++ f_disj A0 B0 :: g0) (f_imp A B::l) A).
eapply IHm2.
rewrite <- H2.
try_seqle.
apply_structural H4.
apply_structural H6.
eapply seqle_le with (n:=n1); [lia|].
apply_structural H3.

assert (seq f (g1++f_disj A0 B0::g0) (B::l) C).
eapply IHm2.
rewrite <- H2.
try_seqle.
apply_structural H4.
apply_structural H6.
eapply seqle_le with (n:=n2); [lia|].
apply_structural H3.

assert (seq f (g1++f_disj A0 B0::g0) (f_imp A B::l) C).
try_seq; norm_list; auto.

apply_seq_seqle H7.
apply_seq_seqle H8.

try_seq; norm_list.
eapply IH1 with (m:=x+x0+1).
apply_seqle_le_struct H4.
try_seqle; norm_list.
apply_structural H7.
apply_structural H8.

eapply IH1 with (m:=x+x0+1).
apply_seqle_le_struct H6.
try_seqle; norm_list.
apply_structural H7.
apply_structural H8.

SSSSSCase "imp_l2a".
assert (seq f (g1 ++ f_imp A0 B0 :: g0) (f_imp A B::l) A).
eapply IHm2.
rewrite <- H2.
try_seqle.
apply_structural H4.
apply_structural H6.
apply_seqle_le_struct H3.

assert (seq f (g1++f_imp A0 B0::g0) (B::l) C).
eapply IHm2.
rewrite <- H2.
try_seqle.
apply_structural H4.
apply_structural H6.
apply_seqle_le_struct H5.

assert (seq f (g1++f_imp A0 B0::g0) (f_imp A B::l) C).
try_seq; norm_list; auto.

apply_seq_seqle H7.
apply_seq_seqle H8.

try_seq; norm_list.
eapply seqle_seq.
apply_structural H4.

eapply IH1 with (m:=x+x0+1).
apply_seqle_le_struct H6.
try_seqle; norm_list.
apply_structural H7.
apply_structural H8.

SSSSSCase "imp_l2b".
try_seq.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
apply_structural H0.

SSSSSCase "imp_l2b".
try_seq_b.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
apply_structural H0.

SSSSSCase "imp_l1".
try_seq.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
inversion_and_apply.

SSSSSCase "imp_l3".
try_seq.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
inversion_and_apply.

SSSSSCase "imp_r".
assert (seq f g2 l A).
eapply IHm2; auto.
apply_seqle_le_struct H3.

assert (seq f g2 (B::l) C).
eapply IHm2; auto.
apply_structural H.
apply_seqle_le_struct H5.

apply_seq_seqle H4.
assert (seq f g2 l B).
destruct (IHA1 x n0) as [IHAA1 [IHAA2 IHAA3]].
apply IHAA1; auto.
apply_structural H9.

apply_seq_seqle H6.
apply_seq_seqle H7.
destruct (IHA2 x1 x0) as [IHBB1 [IHBB2 IHBB3]].
eapply IHBB1; auto.

SSSSCase "imp_l2b".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3].

SSSSSCase "conj_l3".
try_seq; norm_list.
eapply IH2 with (m:=n1+n2+1).
apply_seqle_le_struct H6.
try_seqle_b; norm_list.

assert ( seqle n2 ((f1 ++ (B :: c0) :: H4) ++ (p1 ++ A0 :: B0 :: p2) :: f3) (f_imp A B :: g2) c C).
eapply inversion_seqle_conj_l3_mid_mid; norm_list; auto.
norm_list_all; auto.

assert(
  seqle n1 ((A0 :: B0 :: p1 ++ p2) :: f1 ++ c :: H4 ++ f3) 
     (f_imp A B :: g2) c0 A).
eapply inversion_seqle_conj_l3.
apply_structural H3.
apply_structural H8.

assert(
   seqle n2 ((A0 :: B0 :: p1 ++ p2) :: f1 ++ (B :: c0) :: H4 ++ f3)
     (f_imp A B :: g2) c C).
eapply inversion_seqle_conj_l3.
apply_structural H3.
apply_structural H7.

SSSSSCase "disj_l2a".
assert (seq (f1++l::f2) (g1++f_disj A0 B0::g0) p A).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H3.

assert (seq (f1++(B::p)::f2) (g1++f_disj A0 B0::g0) l C).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H5.

assert (seq (f1++([]++f_imp A B::p)::f2) (g1++f_disj A0 B0::g0) l C).
eapply seq_imp_l3; norm_list.
apply_seq_seqle H7.
eapply seqle_seq.
apply_structural H7.
auto.
norm_list_all.

apply_seq_seqle H9.

try_seq_b.
eapply exchange_seq_p_to_mid.
eapply IH3.
apply_seqle_le_struct H4.
apply_structural H9.

eapply exchange_seq_p_to_mid.
eapply IH3.
apply_seqle_le_struct H6.
apply_structural H9.

SSSSSCase "disj_l2b".
rewrite app_comm_cons.
try_seq_b; norm_list.
eapply IH2.
apply_seqle_le.
apply_structural H0.

eapply IH2.
apply_seqle_le.
apply_structural H0.

SSSSSCase "disj_l3".
try_seq; norm_list.
eapply IH2.
apply_seqle_le.
assert (seqle (S m) ((p1 ++ A0 :: p2) :: (f1 ++ c0 :: H4) ++ f3) (f_imp A B :: g2) c C).
eapply inversion_seqle_disj_l3a_mid with (B:=B0).
apply_structural H0.
apply_structural H8.

eapply IH2.
apply_seqle_le.
assert (seqle (S m) ((p1 ++ B0 :: p2) :: (f1 ++ c0 :: H4) ++ f3) (f_imp A B :: g2) c C).
eapply inversion_seqle_disj_l3b_mid with (A:=A0).
apply_structural H0.
apply_structural H8.

SSSSSCase "imp_l2a".
assert (seq (f1++l::f2) (g1++f_imp A0 B0::g0) p A).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H3.

assert (seq (f1++(B::p)::f2) (g1++f_imp A0 B0::g0) l C).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H5.

apply_seq_seqle H7.
apply_seq_seqle H8.

try_seq_b.
eapply seqle_seq.
apply_structural H4.

eapply exchange_seq_p_to_mid.
eapply (IH3 (x+x0+1)).
apply_seqle_le_struct H6.
assert (
  seqle (x + x0 + 1) ([]++([]++f_imp A B :: B0 :: p) :: f1 ++ f2)
    (g1 ++ f_imp A0 B0 :: g0) l C).
eapply seqle_imp_l3; norm_list.
apply_seqle_le_struct H7.
apply_seqle_le_struct H8.
apply_structural H9.

SSSSSCase "imp_l2b".
assert (seq (f1 ++ p0 :: f2) (g1 ++ f_imp A0 B0 :: g0) p A).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H3.

assert (seq (f1 ++ (B :: p) :: f2) (g1 ++ f_imp A0 B0 :: g0) p0 C).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H5.

assert (seq (f1 ++ ([]++f_imp A B :: p) :: f2) (g1 ++ f_imp A0 B0 :: g0) p0 C).
eapply seq_imp_l3; norm_list; auto.
apply_seq_seqle H4.
eapply seqle_seq; apply_structural H4.
norm_list_all.

apply_seq_seqle H4.
apply_seq_seqle H8.
apply_seq_seqle H9.

try_seq.
eapply seqle_seq.
apply_structural H6.

eapply exchange_seq_p_to_mid.
eapply (IH3 x1).
apply_seqle_le_struct H7.
apply_structural H9.

SSSSSCase "imp_l2b".
assert (seq (f1 ++ c :: f3) (g1 ++ f_imp A0 B0 :: g0) p0 A).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H3.

assert (seq (f1 ++ (B :: p0) :: f3) (g1 ++ f_imp A0 B0 :: g0) c C).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H5.

assert (seq (f1 ++ ([]++f_imp A B :: p0) :: f3) (g1 ++ f_imp A0 B0 :: g0) c C).
eapply seq_imp_l3; norm_list; auto.
apply_seq_seqle H4.
eapply seqle_seq; apply_structural H4.
norm_list_all.

apply_seq_seqle H4.
apply_seq_seqle H8.
apply_seq_seqle H9.

try_seq_b.
eapply seqle_seq.
apply_structural H.

eapply exchange_seq_p_to_mid.
eapply (IH3 x1).
apply_seqle_le_struct H7.
apply_structural H9.

SSSSSCase "imp_l2b".
rewrite app_comm_cons.
try_seq_b; norm_list.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
apply_structural H0.

SSSSSCase "imp_l2b".
try_seq_b; norm_list.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
apply_structural H0.

SSSSSCase "imp_l2b".
try_seq_b; norm_list.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
apply_structural H0.

SSSSSCase "imp_l1".
try_seq.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
inversion_and_apply.

SSSSSCase "imp_l3".
try_seq.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
inversion_and_apply.

SSSSSCase "imp_l3".
rewrite app_comm_cons.
try_seq; norm_list.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
assert (
  seqle (S m) ((B0 :: p1 ++ p2) ::f1 ++ c0 :: H4 ++ f3)
     (f_imp A B :: g2) c C).
eapply weakening_imp_seqle_l3 with (A:=A0).
apply_structural H0.
apply_structural H8.

SSSSSCase "imp_l3".
try_seq; norm_list.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
assert (
  seqle (S m) ((B0 :: p1 ++ p2) :: f0 ++ f2) (f_imp A B :: g2) c C).
eapply weakening_imp_seqle_l3 with (A:=A0).
apply_structural H0.
apply_structural H8.

SSSSSCase "imp_l3".
try_seq; norm_list.
eapply seqle_seq.
apply_structural H6.

eapply IH2.
apply_seqle_le_struct H7.
assert (
  seqle (S m) ((B0 :: p1 ++ p2) :: H4 ++ f0 ++ p :: f2)
     (f_imp A B :: g2) c C).
eapply weakening_imp_seqle_l3 with (A:=A0).
apply_structural H0.
apply_structural H8.

SSSSSCase "imp_r".
assert (seq (f1++l::f2) g2 p A).
eapply IHm2; auto.
apply_structural H.
apply_seqle_le_struct H3.

apply_seq_seqle H4.
destruct (IHA1 x n0) as [IHAA1 [IHAA2 IHAA3]].
assert (seq (l :: f1 ++ f2) g2 p B).
eapply IHAA1; auto.
apply_structural H9.

assert (seq (f1 ++ (B :: p) :: f2) (g2) l C).
eapply IHm2.
apply_structural H.
apply_seqle_le_struct H5.
apply_seq_seqle H7.

apply_seq_seqle H6.
destruct (IHA2 x1 x0) as [IHBB1 [IHBB2 IHBB3]].
eapply exchange_seq_p_to_mid.
eapply IHBB3; auto.

SSSSSCase "box_l3".
try_seq; norm_list.
eapply IH2; norm_list.
apply_seqle_le_struct H4.
assert (
  seqle (S m) ((p1 ++ p2) :: f1 ++ c0 :: H4 ++ f3)
     (A0 :: f_imp A B :: g2) c C).
eapply inversion_seqle_box_l3.
apply_structural H0.
apply_structural H7.

SSSSSCase "dia_l3".
try_seq.
eapply IH2; norm_list.
apply_seqle_le_struct H4.
assert (
  seqle (S m) ([A0] :: (p1 ++ p2) :: f1 ++ c0 :: H4 ++ f3)
         (f_imp A B :: g2) c C).
eapply inversion_seqle_dia_l3.
apply_structural H0.
apply_structural H7.

SSSCase "cut3".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall1 IHm1 IHm2 IHm3].

SSSSCase "disj_l3".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3].

SSSSSCase "disj_l2b".
try_seq_b; norm_list.
eapply IH3.
apply_seqle_le_struct H5.
apply_structural H0.
eapply IH3.
apply_seqle_le_struct H6.
apply_structural H0.

SSSSSCase "imp_l2b".
try_seq_b; norm_list.
eapply seqle_seq; apply_structural H5.
eapply IH3.
apply_seqle_le_struct H6.
apply_structural H0.

SSSSSCase "imp_l2b".
rewrite app_comm_cons.
try_seq_b; norm_list.
eapply seqle_seq; apply_structural H5.
eapply IH3.
apply_seqle_le_struct H6.
apply_structural H0.

SSSSSCase "imp_l3".
try_seq; norm_list.
eapply seqle_seq; apply_structural H5.
eapply IH3.
apply_seqle_le_struct H6.
inversion_and_apply.

SSSSSCase "imp_r".
assert (seq (l::f2) g p2 A).
eapply IHm1; auto.
apply_seqle_le_struct H3.
apply_seq_seqle H5.

destruct (IHA1 x n0) as [IHAA1 [IHAA2 IHAA3]].
assert (seq (l::f2) g p2 B).
eapply IHAA1; auto.
apply_seq_seqle H6.

destruct (IHA2 x0 n2) as [IHBB1 [IHBB2 IHBB3]].
apply IHBB3; auto.

SSSSSCase "dia_l3".
try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
apply_seqle_le_struct H5.
eapply exchange_seqle_p_pred.
eapply inversion_seqle_dia_l3.
apply_structural H0.

SSSSSCase "dia_l2".
try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
apply_seqle_le_struct H5.
eapply exchange_seqle_p_pred.
eapply inversion_seqle_dia_l2.
apply_structural H0.

SSSSSCase "dia_l1".
try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
apply_seqle_le_struct H5.
eapply exchange_seqle_p_pred.
eapply inversion_seqle_dia_l1.
apply_structural H0.

SSSSSCase "dia_l3".
try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
apply_seqle_le_struct H5.
eapply exchange_seqle_p_pred.
assert (
  seqle (S m) ([A0] :: (p1 ++ p0) :: (f_imp A B :: p2) :: f1 ++ f0)
         g c C).
eapply inversion_seqle_dia_l3.
apply_structural H0.
apply_structural H5.

SSSSSCase "dia_l3".
try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IHm3.
eapply exchange_seqle_p_pred.
eapply inversion_seqle_dia_l1.
apply_structural H0.
apply_seqle_le_struct H3.
Qed.
