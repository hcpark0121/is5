Require Import contraction.

(** contraction_global.v

  - Author : Hyungchul Park
  contraction_global consists of two theorems (contraction_gl, contraction_pg).
  
  These theorems wasn't included in the theorem contraction since these two are not
  necessary in simultaenuous proof of contraction.

  contraction_gl : contraction of a formula in l1 which has a copy in l2.
  contraction_pg : contraction of a formula in l3 which has a copy in l2.
  
  Since a formula in global context has more powerful info, we can prove the same conclusion
  without local formula if we have a copy in global context.

  proof sketch for this theorem is the same as one in contraction.v
*)

Theorem contraction_global:
  forall (n:nat),
    (forall (f:frame) (g l:context) (A C:formula),
      seqle n f (A::g) (A::l) C ->
      seqle n f (A::g) l C) /\
    (forall (f:frame) (p g l:context) (A C:formula),
      seqle n ((A::p)::f) (A::g) l C ->
      seqle n (p::f) (A::g) l C).
Proof.
  eapply complete_nat_ind.

Case "n = 0".
  repeat split; intros;
  inversion H; subst; 
  repeat list_eq_mismatch_analysis;
  contradict_plus_eq_O;
  tryall_seqle_constr eauto eauto.

Case "n = S n".
  intros.
  assert (forall (m : nat) (f : frame) (g l : context) (A C : formula),
       m < n -> seqle m f (A :: g) (A :: l) C -> 
       seqle m f (A :: g) l C) as IH1.
  intros.
  eapply H; eauto.
  
  assert (forall (m:nat) (f : frame) (p g l : context) (A C : formula),
       m < n -> seqle m ((A :: p) :: f) (A :: g) l C -> 
       seqle m (p :: f) (A :: g) l C) as IH2.
  intros.
  eapply H; eauto.
  
  clear H.

  split; intros.
  
SCase "contraction_gl".
  inversion H; subst;
  repeat list_eq_mismatch_analysis;
  let tac:=
    norm_list; auto;
    try solve [eapply IH1; [omega|auto]]
  in
  tryall_seqle_constr tac tac.

  SSCase "conj_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|].
  eapply exchange_seqle_l2_pred.
  eapply IH1; [omega|].
  eapply exchange_seqle_l2_pred.
  eapply exchange_seqle_l1_pred.
  eauto.

  SSCase "conj_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|].
  eapply exchange_seqle_l2_pred.
  eapply IH1; [omega|].
  eapply exchange_seqle_l2_pred.
  eapply exchange_seqle_l1_pred.
  eauto.
  
  SSCase "disj_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto using exchange_seqle_l1_pred].
  eapply IH1; [omega|eauto using exchange_seqle_l1_pred].
  
  SSCase "disj_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto using exchange_seqle_l1_pred].
  eapply IH1; [omega|eauto using exchange_seqle_l1_pred].

  SSCase "imp_l2".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto].
  eapply IH1; [omega|eauto using exchange_seqle_l1_pred].

  SSCase "imp_l2".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto].
  eapply IH1; [omega|eauto using exchange_seqle_l1_pred].

  SSCase "imp_l2b".
  try_seqle_b; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH2; [omega|eauto using exchange_seqle_p_to_begin].
  eapply IH1; [omega|eauto].

  SSCase "imp_l2b".
  try_seqle_b; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH2; [omega|eauto using exchange_seqle_p_to_begin].
  eapply IH1; [omega|eauto].

  SSCase "imp_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH2; [omega|eauto using exchange_seqle_p_to_begin].
  eapply IH1; [omega|eauto].

  SSCase "imp_r".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto using exchange_seqle_l1_pred].

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply contraction_l2.
  eauto using inversion_seqle_box_l2, exchange_seqle_l2_pred.

  SSCase "box_l1".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH1; [omega|eauto using exchange_seqle_l2_pred].

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply contraction_l2.
  eauto using inversion_seqle_box_l1.

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH1; [omega|eauto using exchange_seqle_l2_pred].

  SSCase "box_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH1; [omega|eauto using exchange_seqle_l2_pred].

  SSCase "box_r".
  try_seqle; norm_list.
  eapply IH2; [omega|eauto].

  SSCase "dia_l1".
  try_seqle; norm_list.
  eapply contraction_pp.
  eauto using inversion_seqle_dia_l2.

  SSCase "dia_l2".
  try_seqle; norm_list.
  eapply contraction_pp.
  eauto using inversion_seqle_dia_l1.

  SSCase "dia_rb".
  try_seqle_b; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH2; [omega|eauto using exchange_seqle_p_to_begin].

SCase "contraction_pg".
  inversion H; subst;
  repeat list_eq_mismatch_analysis;
  let tac:=
    norm_list; auto;
    try solve [eapply IH2; [omega|auto]];
    try solve [eapply IH1; [omega|auto]]
  in
  tryall_seqle_constr tac tac.

  SSCase "conj_l2".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|].
  eapply exchange_seqle_l2_pred.
  eapply exchange_seqle_l3_pred_pred.
  eauto using inversion_seqle_conj_l3.

  SSCase "conj_l2".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|].
  eapply exchange_seqle_l2_pred.
  eapply exchange_seqle_l3_pred_pred.
  eauto using inversion_seqle_conj_l2.

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|].
  eapply exchange_seqle_l2_pred.
  eauto.

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply contraction_l2.
  eapply inversion_seqle_box_l3.
  eauto.

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|].
  eapply exchange_seqle_l2_pred.
  eauto.

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply contraction_l2.
  eapply inversion_seqle_box_l2.
  eauto.

  SSCase "box_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|eauto using exchange_seqle_l2_pred].

  SSCase "box_r".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|eauto using exchange_seqle_l2_pred].

  SSCase "box_r".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH2; [omega|eauto using exchange_seqle_p_pred].

  SSCase "dia_l1".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH2; [omega|eauto using exchange_seqle_p_pred].

  SSCase "dia_l2".
  try_seqle; norm_list.
  eapply contraction_pp.
  do 2 eapply exchange_seqle_p_pred2.
  eapply inversion_seqle_dia_l3.
  eauto.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH2; [omega|eauto using exchange_seqle_p_pred].

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply contraction_pp.
  eapply inversion_seqle_dia_l2.
  auto.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH2; [omega|].
  eauto.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH2; [omega|].
  eauto.
Qed.


Theorem contraction_gl:
  forall (n:nat) (f : frame) (g l : context) (A C : formula),
    seqle n f (A :: g) (A :: l) C -> seqle n f (A :: g) l C.
Proof.
  eapply contraction_global.
Qed.

Theorem contraction_pg:
  forall (n:nat) (f : frame) (p g l : context) (A C : formula),
    seqle n ((A :: p) :: f) (A :: g) l C -> seqle n (p :: f) (A :: g) l C.
Proof.
  eapply contraction_global.
Qed.


