Require Import patterns.
Require Import exchange.


(** cut_p.v
  - Author : Hyungchul Park
    
  see cut_top.v and cut_disj.v
*)

Theorem cut_p :
   forall n n0 m : nat,
   (forall (f : frame) (g l : context) (C : formula),
    seqle n0 f g l (f_p n) -> seqle m f g (f_p n :: l) C -> seq f g l C) /\
   (forall (f : frame) (g l : context) (C : formula),
    seqle n0 (l :: f) g [] (f_p n) ->
    seqle m f (f_p n :: g) l C -> seq f g l C) /\
   (forall (f : frame) (g l p : context) (C : formula),
    seqle n0 (l :: f) g p (f_p n) ->
    seqle m ((f_p n :: p) :: f) g l C -> seq (p :: f) g l C).
Proof.
intros n.

intros n0 m.
generalize dependent n0.
induction m.

SCase "m=0".
intro n0.
repeat split; intros.

SSCase "cut1".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

eapply seqle_seq with (n:=n0).
apply_structural H.

SSCase "cut2".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

eapply seqle_seq with (n:=n0).
apply_structural H.

SSCase "cut3".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

SCase "m=S m".

destruct_cut_IH.

intro n0.
repeat split; intros.

SSCase "cut1".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall1 IH1 IH2 IH3].

eapply seqle_seq; apply H.

SSCase "cut2".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall1 IH1 IH2 IH3].

eapply seqle_seq.
apply_structural H.

SSCase "cut3".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall1 IH1 IH2 IH3].

try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
eapply exchange_seqle_p_pred.
inversion_and_apply.
apply_seqle_le_struct H3.
Qed.
