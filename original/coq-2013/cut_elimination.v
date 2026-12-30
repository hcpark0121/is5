Require Import sequent.
Require Import patterns.
Require Import cut_top.
Require Import cut_p.
Require Import cut_bot.
Require Import cut_conj.
Require Import cut_disj.
Require Import cut_imp.
Require Import cut_box.
Require Import cut_dia.

(** cut_elimination.v
   - Author : Hyungchul Park

   The proof of cut_elimination was splitted into 8 files. Each file corresponds to
   a subgoal of induction on cut formula A.
   In each subgoal, we have IH which has cut formulas as subformulas of A.
   So, we are free to use IH with subformulas of A regardless of the derivation size
   of premises.
   Explanation on the proof of subgoals is in cut_top.v, cut_disj.v.
*)

Theorem cut_elimination:
  forall (A:formula) (n m:nat),
    (forall (f:frame) (g l:context) (C:formula),
      seqle n f g l A -> seqle m f g (A::l) C -> seq f g l C) /\
    (forall (f:frame) (g l:context) (C:formula),
      seqle n (l::f) g [] A -> seqle m f (A::g) l C -> seq f g l C) /\
    (forall (f:frame) (g l p:context) (C:formula),
      seqle n (l::f) g p A -> seqle m ((A::p)::f) g l C -> seq (p::f) g l C).
Proof.

induction A.

Case "f_top".
apply cut_top.

Case "f_p".
apply cut_p.

Case "f_bot".
apply cut_bot.

Case "f_conj".
apply cut_conj; auto.

Case "f_disj".
apply cut_disj; auto.

Case "f_imp".
apply cut_imp; auto.

Case "f_box".
apply cut_box; auto.

Case "f_dia".
apply cut_dia; auto.
Qed.

Theorem cut_elimination_seq:
  forall (A:formula),
    (forall (f:frame) (g l:context) (C:formula),
      seq f g l A -> seq f g (A::l) C -> seq f g l C) /\
    (forall (f:frame) (g l:context) (C:formula),
      seq (l::f) g [] A -> seq f (A::g) l C -> seq f g l C) /\
    (forall (f:frame) (g l p:context) (C:formula),
      seq (l::f) g p A -> seq ((A::p)::f) g l C -> seq (p::f) g l C).
Proof.
  intros; repeat split; intros.

  apply_seq_seqle H.
  apply_seq_seqle H0.
  destruct (cut_elimination A x x0) as [cut1 [cut2 cut3]].
  eapply cut1; auto.
  
  apply_seq_seqle H.
  apply_seq_seqle H0.
  destruct (cut_elimination A x x0) as [cut1 [cut2 cut3]].
  eapply cut2; auto.

  apply_seq_seqle H.
  apply_seq_seqle H0.
  destruct (cut_elimination A x x0) as [cut1 [cut2 cut3]].
  eapply cut3; auto.
Qed.


  

