Require Import inversion.
Require Import exchange.
Require Import patterns.
Require Import exchange.

(** cut_box.v
  - Author : Hyungchul Park
    
  see cut_top.v and cut_disj.v
*)


Theorem cut_box :
  forall (A:formula),
    (forall n m : nat,
         (forall (f : frame) (g l : context) (C : formula),
          seqle n f g l A -> seqle m f g (A :: l) C -> seq f g l C) /\
         (forall (f : frame) (g l : context) (C : formula),
          seqle n (l :: f) g [] A -> seqle m f (A :: g) l C -> seq f g l C) /\
         (forall (f : frame) (g l p : context) (C : formula),
          seqle n (l :: f) g p A ->
          seqle m ((A :: p) :: f) g l C -> seq (p :: f) g l C)) ->
   (forall n m : nat,
   (forall (f : frame) (g l : context) (C : formula),
    seqle n f g l (f_box A) ->
    seqle m f g (f_box A :: l) C -> seq f g l C) /\
   (forall (f : frame) (g l : context) (C : formula),
    seqle n (l :: f) g [] (f_box A) ->
    seqle m f (f_box A :: g) l C -> seq f g l C) /\
   (forall (f : frame) (g l p : context) (C : formula),
    seqle n (l :: f) g p (f_box A) ->
    seqle m ((f_box A :: p) :: f) g l C -> seq (p :: f) g l C)).
Proof.

intros A IHA.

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

destruct_cut_IH.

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

destruct IHm as [IHm1 [IHm2 IHm3]].

repeat split; intros.


SSSCase "cut1".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3].

SSSSCase "box_r".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall1 IHm1 IHm2 IHm3].

destruct (IHA n0 n1) as [IHA1 [IHA2 IHA3]].
eapply IHA2; auto.

SSSCase "cut2".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall1 IHm1 IHm2 IHm3].

SSSSCase "box_l2".
destruct (IHA (S n) n0) as [IHA1 [IHA2 IHA3]].
eapply IHA2; auto.
eapply inversion_seqle_box_r.
apply_structural H.

SSSCase "cut3".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall1 IHm1 IHm2 IHm3].

SSSSCase "box_l3".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try contradict_list_nil;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3].

SSSSSCase "disj_l2b".
try_seq_b; norm_list.
eapply IH3.
apply_seqle_le_struct H4.
apply_structural H0.
eapply IH3.
apply_seqle_le_struct H5.
apply_structural H0.

SSSSSCase "imp_l2b".
try_seq_b; norm_list.
eapply seqle_seq; apply_structural H5.
eapply IH3.
apply_seqle_le_struct H5.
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

SSSSSCase "box_r".
destruct (IHA (S n) n0) as [IHA1 [IHA2 IHA3]].
eapply IHA2; auto.
eapply exchange_seqle_p_pred.
eapply inversion_seqle_box_r.
apply_structural H.

SSSSSCase "dia_l3".
try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
apply_seqle_le_struct H4.
eapply exchange_seqle_p_pred.
eapply inversion_seqle_dia_l3.
apply_structural H0.

SSSSSCase "dia_l2".
try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
apply_seqle_le_struct H4.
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
  seqle (S m) ([A] :: (p1 ++ p0) :: (f_box A0 :: p2) :: f1 ++ f0)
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
