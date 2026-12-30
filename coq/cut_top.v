Require Import sequent.
Require Import exchange.
Require Import patterns.

(** cut_top.v

   - Author : Hyungchul Park

   cut_top is the easiest among those subgoals of cut elimination
   since f_top on conclusion can be proved with any size, any contexts.
   - We use induction on m so that we can use IH. The IH requires the proof of
   right premise to be less than m.
   - We apply inversion on H0 and have formulas in the contexts.
   - Since we have formulas in the contexts, we may apply seq contructor for the goal.
   - For those subgoals resulting from previous constructor, we apply IH by calling
     apply_IHall of patterns.v
*)

Theorem cut_top :
   forall n m : nat,
   (forall (f : frame) (g l : context) (C : formula),
    seqle n f g l f_top -> seqle m f g (f_top :: l) C -> seq f g l C) /\
   (forall (f : frame) (g l : context) (C : formula),
    seqle n (l :: f) g [] f_top -> seqle m f (f_top :: g) l C -> seq f g l C) /\
   (forall (f : frame) (g l p : context) (C : formula),
    seqle n (l :: f) g p f_top ->
    seqle m ((f_top :: p) :: f) g l C -> seq (p :: f) g l C).
Proof.

intros n0 m.
generalize dependent n0.
induction m.

Case "m=0".
intro n0.
repeat split; intros.

SCase "cut1".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
constructor.

SCase "cut2".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
constructor.

SCase "cut3".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try_seq.

Case "m=S m".

destruct_cut_IH.

intro n0.
repeat split; intros.

SCase "cut1".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
apply_IHall1 IH1 IH2 IH3.

SCase "cut2".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
apply_IHall1 IH1 IH2 IH3.

SCase "cut3".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
apply_IHall1 IH1 IH2 IH3.

try_seq; norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
eapply exchange_seqle_p_pred.
inversion_and_apply.
apply_seqle_le_struct H3.
Qed.
