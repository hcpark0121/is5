Require Import patterns.
Require Import exchange.

(** cut_top.v
  - Author : Hyungchul Park
    
  see cut_top.v and cut_disj.v
*)

Theorem cut_bot :
   forall n m : nat,
   (forall (f : frame) (g l : context) (C : formula),
    seqle n f g l f_bot -> seqle m f g (f_bot :: l) C -> seq f g l C) /\
   (forall (f : frame) (g l : context) (C : formula),
    seqle n (l :: f) g [] f_bot -> seqle m f (f_bot :: g) l C -> seq f g l C) /\
   (forall (f : frame) (g l p : context) (C : formula),
    seqle n (l :: f) g p f_bot ->
    seqle m ((f_bot :: p) :: f) g l C -> seq (p :: f) g l C).
Proof.
(* Rocq 9: the destructured induction hypothesis names its size argument m. *)

induction n.

SCase "n=0".
intro m0.
repeat split; intros.

SSCase "cut1".
inversion H; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

SSCase "cut2".
inversion H; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

contradict_list_nil.

SSCase "cut3".
inversion H; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

SCase "n=S n".

destruct_cut_IH.

intro m0.
repeat split; intros.

SSCase "cut1".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3].

SSCase "cut2".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3];
try solve [contradict_list_nil].

SSSCase "disj_l2a".
try_seq.
eapply IH1 with (m:=0);
[apply_seqle_le_struct H2|
 tryall_seqle_constr auto auto].
eapply IH1 with (m:=0);
[apply_seqle_le_struct H3|
 tryall_seqle_constr auto auto].

SSSCase "imp_l2a".
try_seq.
eapply seqle_seq;
apply_structural H2.
eapply IH1 with (m:=0);
[apply_seqle_le_struct H3|
 tryall_seqle_constr auto auto].

SSSCase "imp_l2a".
try_seq.
eapply seqle_seq; apply_structural H3.
eapply IH2 with (m:=0);
[apply_seqle_le_struct H3|
 tryall_seqle_constr auto auto].

SSSCase "imp_l2b".
try_seq_b.
eapply seqle_seq; apply_structural H3.
eapply IH2 with (m:=0);
[apply_seqle_le_struct H3|
 tryall_seqle_constr auto auto].

SSSCase "imp_l3".
try_seq.
eapply seqle_seq; apply_structural H3.
eapply IH2 with (m:=0);
[apply_seqle_le_struct H3|
 tryall_seqle_constr auto auto].

SSSCase "imp_l3".
try_seq.
eapply seqle_seq; apply_structural H3.
eapply IH2 with (m:=0);
[apply_seqle_le_struct H3|
 tryall_seqle_constr auto auto].

SSCase "cut3".
inversion H; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall IH1 IH2 IH3];
try solve [contradict_list_nil].

SSSCase "disj_l2b".
try_seq_b; norm_list.
eapply IH3 with (m:=0);
[apply_seqle_le_struct H2|tryall_seqle_constr idtac idtac].
eapply IH3 with (m:=0);
[apply_seqle_le_struct H3|tryall_seqle_constr idtac idtac].

SSSCase "imp_l2b".
try_seq_b; norm_list.
eapply seqle_seq; apply_structural H2.
eapply IH3 with (m:=0);
[apply_seqle_le_struct H3|tryall_seqle_constr idtac idtac].

SSSCase "imp_l2b".
rewrite app_comm_cons; try_seq_b; norm_list.
eapply seqle_seq; apply_structural H2.
eapply IH3 with (m:=0);
[apply_seqle_le_struct H3|tryall_seqle_constr idtac idtac].

SSSCase "imp_l3".
try_seq; norm_list.
eapply seqle_seq; apply_structural H2.
eapply IH3 with (m:=0);
[apply_seqle_le_struct H3|tryall_seqle_constr idtac idtac].

SSSCase "dia_l3".
try_seq; norm_list.
eapply exchange_seq_p_pred; eapply IH3 with (m:=0);
[apply_seqle_le_struct H2|tryall_seqle_constr idtac idtac].

SSSCase "dia_l2".
try_seq; norm_list.
eapply exchange_seq_p_pred; eapply IH3 with (m:=0);
[apply_seqle_le_struct H2|tryall_seqle_constr idtac idtac].

SSSCase "dia_l1".
try_seq; norm_list.
eapply exchange_seq_p_pred; eapply IH3 with (m:=0);
[apply_seqle_le_struct H2|tryall_seqle_constr idtac idtac].

SSSCase "dia_l3".
rewrite app_comm_cons; try_seq; norm_list.
eapply exchange_seq_p_pred; eapply IH3 with (m:=0);
[apply_seqle_le_struct H2|tryall_seqle_constr idtac idtac].
Qed.
