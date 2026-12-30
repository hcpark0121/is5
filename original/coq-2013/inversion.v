Require Export weakening.

(** inversion.v
   
   - Author : Hyungchul Park
   Inversion theorems show that we can derive premises from the conclusion of inference rules.
   Not all of the inference rules have inversion properties.
   We have a naming convention for lemmas here

<<
   inversion_(seq|seqn|seqle)_(conj|disj|box|dia)_(l1|l2|l3|p)(_(mid|pred|to_mid|to_pred|pred_pred))?
>>
 
  We have the typical form of proof which I covered in weakening.v file.
  But, tac part is complicated because some formulas, contexts are scrambled
  in terms of order of a list.
  I manually inserted lines which make the goal comply a hypothesis.
  Thoses lines apply exchange theorems to change order.

  We have inversion for conj, disj, box, dia. It is impossible to have inversion on implication.
  For implication, refer to weakening_imp.v file.
*)

Theorem inversion_seqn_conj_l13 :
  forall (n:nat),
    (forall (f:frame) (g l:context) (A B C:formula),
      seqn n f g (f_conj A B::l) C ->
      seqle n f g (A::B::l) C) /\
    (forall (f:frame) (p g l:context) (A B C:formula),
      seqn n ((f_conj A B::p)::f) g l C ->
      seqle n ((A::B::p)::f) g l C).
Proof.
  eapply complete_nat_ind.
  
  split; intros;

  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.

  intros; split; intros.

  let tac :=
    norm_list;
    try solve [eapply H with (A:=A); [omega|auto]];
    try solve [
      eapply exchange_seqle_p_to_mid;
      eapply H with (A:=A); [omega|auto]];
    try solve [
      eapply exchange_seqle_l1_pred2;
      eapply exchange_seqle_l1_pred2;
      eapply H with (A:=A); [omega|auto]]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  Case "principal formula".
  eauto with arith.


  let tac :=
    norm_list;
    try solve [eapply H with (A:=A); [omega|auto]];
    try solve [
      eapply exchange_seqle_p_pred;
      eapply H with (A:=A); [omega|auto]](*;
    try solve [
      eapply exchange_seqle_l1_pred2;
      eapply exchange_seqle_l1_pred2;
      eapply H with (A:=A); [omega|auto]]*)
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  Case "principal formula".
  eauto with arith.

  Case "disj_l2b".
  try_seqle_b; norm_list.
  eapply exchange_seqle_l3_pred_pred2;
  eapply exchange_seqle_l3_pred_pred2.
  eapply H; [omega|].
  eapply exchange_seqn_l3_pred_pred; auto.

  eapply exchange_seqle_l3_pred_pred2;
  eapply exchange_seqle_l3_pred_pred2.
  eapply H; [omega|].
  eapply exchange_seqn_l3_pred_pred; auto.

  Case "imp_l2b".
  try_seqle_b; norm_list.

  eapply H; [omega|auto].
  eapply exchange_seqle_l3_pred_pred2;
  eapply exchange_seqle_l3_pred_pred2.
  eapply H; [omega|].
  eapply exchange_seqn_l3_pred_pred; auto.
Qed.

Theorem inversion_seqn_conj_l2:
  forall (n:nat),
    (forall (f:frame) (g l:context) (A B C:formula),
      seqn n f (f_conj A B::g) l C ->
      seqle n f (A::B::g) l C) /\ True.
Proof.
  eapply complete_nat_ind.

  split; intros; auto.

  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.

  intros; split; intros; auto.
  let tac :=
    norm_list;
    try solve [eapply H with (A:=A); [omega|auto]](*;
    try solve [
      eapply exchange_seqle_p_to_mid;
      eapply H with (A:=A); [omega|auto]]*);
    try solve [
      eapply exchange_seqle_l2_pred2;
      eapply exchange_seqle_l2_pred2;
      eapply H with (A:=A); [omega|auto]]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  Case "principal formula".
  eauto with arith.
Qed.

Theorem inversion_seqn_disj_l13:
  forall (n:nat),
    (forall (f:frame) (g l:context) (A B C:formula),
      seqn n f g (f_disj A B::l) C ->
      seqle n f g (A::l) C /\ seqle n f g (B::l) C) /\
    (forall (f:frame) (p g l:context) (A B C:formula),
      seqn n ((f_disj A B::p)::f) g l C ->
      seqle n ((A::p)::f) g l C /\ seqle n ((B::p)::f) g l C).
Proof.
  eapply complete_nat_ind.
  
  split; intros; split;
  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.
  
  intros; split; intros; split.

  let tac :=
    norm_list;
    try solve [eapply H with (A:=A) (B:=B); [omega|auto]];
    try solve [
      eapply exchange_seqle_l1_pred;
      eapply H with (A:=A) (B:=B); [omega|eauto]];
    try solve [
      eapply exchange_seqle_p_to_mid;
      eapply H with (A:=A) (B:=B); [omega|eauto]]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  eauto with arith.

  let tac :=
    norm_list;
    try solve [eapply H with (A:=A) (B:=B); [omega|auto]];
    try solve [
      eapply exchange_seqle_l1_pred;
      eapply H with (A:=A) (B:=B); [omega|eauto]];
    try solve [
      eapply exchange_seqle_p_to_mid;
      eapply H with (A:=A) (B:=B); [omega|eauto]]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  eauto with arith.

  let tac :=
    norm_list;
    try solve [eapply H with (A:=A) (B:=B); [omega|auto]];
    try solve [
      eapply exchange_seqle_l3_pred_pred;
      eapply H with (A:=A) (B:=B); [omega|eauto]];
    try solve [
      eapply exchange_seqle_p_pred;
      eapply H with (A:=A) (B:=B); [omega|eauto]]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  eauto with arith.


  let tac :=
    norm_list;
    try solve [eapply H with (A:=A) (B:=B); [omega|auto]];
    try solve [
      eapply exchange_seqle_l3_pred_pred;
      eapply H with (A:=A) (B:=B); [omega|eauto]];
    try solve [
      eapply exchange_seqle_p_pred;
      eapply H with (A:=A) (B:=B); [omega|eauto]]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  eauto with arith.
Qed.
  
Theorem inversion_seqn_box_l13 :
  forall (n:nat),
    (forall (f:frame) (g l:context) (A C:formula),
      seqn n f g (f_box A::l) C ->
      seqle n f (A::g) l C) /\
    (forall (f:frame) (p g l:context) (A C:formula),
      seqn n ((f_box A::p)::f) g l C ->
      seqle n (p::f) (A::g) l C).
Proof.
  eapply complete_nat_ind.
  
  split; intros;
  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.
  
  intros; split; intros.

  let tac :=
    norm_list;
    try solve [eapply H with (A:=A); [omega|eauto]];
    try solve [
      eapply exchange_seqle_p_to_mid;
      eapply H with (A:=A); [omega|eauto]];
    try solve [
      eapply exchange_seqle_l2_pred;
      eapply H with (A:=A); [omega|eauto]];
    try solve [
      match goal with
      | |- seqle _ ?ff _ _ _ =>
        eapply H with (A:=A) (f:=ff); [omega|eauto]
      end]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.
  
  eauto with arith.


  let tac :=
    norm_list;
    try solve [eapply H with (A:=A); [omega|eauto]];
    try solve [
      eapply exchange_seqle_p_pred;
      eapply H with (A:=A); [omega|eauto]];
   try solve [
      eapply exchange_seqle_l2_pred;
      eapply H with (A:=A); [omega|eauto]];
    try solve [
      match goal with
      | |- seqle _ ?ff _ _ _ =>
        eapply H with (A:=A) (f:=ff); [omega|eauto]
      end]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.
  
  eauto with arith.
Qed.

Theorem inversion_seqn_box_l2:
  forall (n:nat),
    (forall (f:frame) (g l:context) (A C:formula),
      seqn n f (f_box A::g) l C ->
      seqle n f (A::g) l C) /\
    True.
Proof.
  eapply complete_nat_ind.
  
  split; intros; auto.
  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.

  intros; split; intros; auto.
  
  let tac :=
    norm_list;
    try solve [eapply H with (A:=A); [omega|eauto]];
    try solve [
      eapply exchange_seqle_l2_pred;
      eapply H with (A:=A); [omega|auto]](*;
    try solve [
      eapply exchange_seqle_l2_pred2;
      eapply exchange_seqle_l2_pred2;
      eapply H with (A:=A); [omega|auto]]*)
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.
  
  eauto with arith.
Qed.

Theorem inversion_seqn_dia_l13 :
  forall (n:nat),
    (forall (f:frame) (g l:context) (A C:formula),
      seqn n f g (f_dia A::l) C ->
      seqle n ([A]::f) g l C) /\
    (forall (f:frame) (p g l:context) (A C:formula),
      seqn n ((f_dia A::p)::f) g l C ->
      seqle n ([A]::p::f) g l C).
Proof.
  eapply complete_nat_ind.
  
  split; intros;
  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.
  
  intros; split; intros.
  
  let tac_IH1 :=
    idtac; match goal with
    | |- seqle _ ([A]::?ff) _ _ _ =>
      eapply H with (A:=A) (f:=ff); [omega|eauto]
    end
  in
  let tac_IH2 :=
    idtac; match goal with
    | |- seqle _ ([A]::?ll::?ff) _ _ _ =>
      eapply H with (A:=A) (f:=ff); [omega|eauto]
    | _ => idtac
    end
  in
  let tac :=
    norm_list;
    try solve [tac_IH1];
    try solve [
      rewrite head_cons with (a:=[A]);
      eapply exchange_seqle_p_mid; norm_list;
      tac_IH2];
    try solve [eapply exchange_seqle_p_pred; tac_IH2];
    try solve [eapply exchange_seqle_p_pred; tac_IH1]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.
  
  eauto with arith.

  let tac_IH1 :=
    idtac; match goal with
    | |- seqle _ ([A]::?ff) _ _ _ =>
      eapply H with (A:=A) (f:=ff); [omega|eauto]
    end
  in
  let tac_IH2 :=
    idtac; match goal with
    | |- seqle _ ([A]::?ll::?ff) _ _ _ =>
      eapply H with (A:=A) (f:=ff); [omega|eauto]
    | _ => idtac
    end
  in
  let tac :=
    norm_list;
    try solve [tac_IH2];
    try solve [tac_IH1];
    try solve [
      eapply exchange_seqle_p_pred2;
      eapply exchange_seqle_p_pred2;
      tac_IH2]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  eauto with arith.
Qed.

Theorem inversion_seqn_dia_l2:
  forall (n:nat),
    (forall (f:frame) (g l:context) (A C:formula),
      seqn n f (f_dia A::g) l C ->
      seqle n ([A]::f) g l C) /\
    True.
Proof.
  eapply complete_nat_ind.
  
  split; intros; auto.
  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.

  intros; split; intros; auto.
  
  let tac_IH :=
    eapply H with (A:=A); [omega|eauto]
  in
  let tac :=
    norm_list;
    try solve [tac_IH];
    try solve [
      eapply exchange_seqle_p_pred;
      tac_IH]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.
  
  eauto with arith.
Qed.

Theorem inversion_seqn_conj_r:
  forall (n:nat),
    (forall (f:frame) (g l:context) (A B:formula),
      seqn n f g l (f_conj A B) ->
      seqle n f g l A) /\
    (forall (f:frame) (g l:context) (A B:formula),
      seqn n f g l (f_conj A B) ->
      seqle n f g l B).
Proof.
  eapply complete_nat_ind.
  
  intros; split; intros;
  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.

  intros; split; intros.

  let tac_IH :=
    eapply H with (A:=A) (B:=B); [omega|eauto]
  in
  let tac :=
    norm_list;
    eauto with arith;
    try solve [tac_IH]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  eauto with arith.


  let tac_IH :=
    eapply H with (A:=A) (B:=B); [omega|eauto]
  in
  let tac :=
    norm_list;
    eauto with arith;
    try solve [tac_IH]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  eauto with arith.
Qed.


(** The following theorems seperate inversion property for each context *)

Theorem inversion_seqle_conj_l1:
  forall (n:nat) (f:frame) (g l:context) (A B C:formula),
    seqle n f g (f_conj A B::l) C -> seqle n f g (A::B::l) C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_conj_l13 with (A:=A) (B:=B).
  auto.
Qed.

Theorem inversion_seqle_conj_l2:
  forall (n:nat) (f:frame) (g l:context) (A B C:formula),
    seqle n f (f_conj A B::g) l C -> seqle n f (A::B::g) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_conj_l2 with (A:=A) (B:=B).
  auto.
Qed.

Theorem inversion_seqle_conj_l3:
  forall (n:nat) (f:frame) (p g l:context) (A B C:formula),
    seqle n ((f_conj A B::p)::f) g l C -> seqle n ((A::B::p)::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_conj_l13.
  auto.
Qed.

Theorem inversion_seqle_disj_l1a:
  forall (n:nat) (f:frame) (g l:context) (A B C:formula),
    seqle n f g (f_disj A B::l) C -> seqle n f g (A::l) C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_disj_l13 with (A:=A) (B:=B).
  auto.
Qed.

Theorem inversion_seqle_disj_l1b:
  forall (n:nat) (f:frame) (g l:context) (A B C:formula),
    seqle n f g (f_disj A B::l) C -> seqle n f g (B::l) C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_disj_l13 with (A:=A) (B:=B).
  auto.
Qed.

Theorem inversion_seqle_disj_l3a:
  forall (n:nat) (f:frame) (p g l:context) (A B C:formula),
    seqle n ((f_disj A B::p)::f) g l C -> seqle n ((A::p)::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_disj_l13 with (A:=A) (B:=B).
  auto.
Qed.

Theorem inversion_seqle_disj_l3b:
  forall (n:nat) (f:frame) (p g l:context) (A B C:formula),
    seqle n ((f_disj A B::p)::f) g l C -> seqle n ((B::p)::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_disj_l13 with (A:=A) (B:=B).
  auto.
Qed.

Theorem inversion_seqle_box_l1:
  forall (n:nat) (f:frame) (g l:context) (A C:formula),
    seqle n f g (f_box A::l) C -> seqle n f (A::g) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_box_l13 with (A:=A).
  auto.
Qed.

Theorem inversion_seqle_box_l2:
  forall (n:nat) (f:frame) (g l:context) (A C:formula),
    seqle n f (f_box A::g) l C -> seqle n f (A::g) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_box_l2 with (A:=A).
  auto.
Qed.

Theorem inversion_seqle_box_l3:
  forall (n:nat) (f:frame) (p g l:context) (A C:formula),
    seqle n ((f_box A::p)::f) g l C -> seqle n (p::f) (A::g) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_box_l13.
  auto.
Qed.

Theorem inversion_seqle_dia_l1:
  forall (n:nat) (f:frame) (g l:context) (A C:formula),
    seqle n f g (f_dia A::l) C -> seqle n ([A]::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_dia_l13 with (A:=A).
  auto.
Qed.

Theorem inversion_seqle_dia_l2:
  forall (n:nat) (f:frame) (g l:context) (A C:formula),
    seqle n f (f_dia A::g) l C -> seqle n ([A]::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_dia_l2 with (A:=A).
  auto.
Qed.

Theorem inversion_seqle_dia_l3:
  forall (n:nat) (f:frame) (p g l:context) (A C:formula),
    seqle n ((f_dia A::p)::f) g l C -> seqle n ([A]::p::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply inversion_seqn_dia_l13.
  auto.
Qed.


Theorem inversion_seqle_conj_l3_mid:
  forall (n:nat) (f:frame) (p1 p2 g l:context) (A B C:formula),
    seqle n ((p1++f_conj A B::p2)::f) g l C ->
    seqle n ((p1++A::B::p2)::f) g l C.
Proof.
  intros.
  eapply exchange_seqle_l3_pred_to_begin in H.
  eapply inversion_seqle_conj_l3 in H.
  eapply exchange_seqle_l3_pred_to_mid.
  rewrite app_comm_cons.
  eapply exchange_seqle_l3_pred_to_mid.
  norm_list.
  eauto.
Qed.

Theorem inversion_seqle_conj_l1_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqle n f g (l1++f_conj A B::l2) C ->
    seqle n f g (l1++A::B::l2) C.
Proof.
  intros.
  eapply exchange_seqle_l1_to_begin in H.
  eapply inversion_seqle_conj_l1 in H.
  rewrite app_comm_cons in H.
  eapply exchange_seqle_l1_to_mid in H.
  norm_list_all.
  replace (l1++A::l2) with ((l1++[A])++l2) in H.
  eapply exchange_seqle_l1_to_mid in H.
  norm_list_all; auto.
  norm_list; auto.
Qed.

Theorem inversion_seqle_disj_l1a_mid:
  forall (n : nat) (f : frame) (g l1 l2 : context) (A B C : formula),
    seqle n f g (l1++f_disj A B :: l2) C -> seqle n f g (l1++ A :: l2) C.
Proof.
  intros.
  eapply exchange_seqle_l1_to_mid.
  eapply inversion_seqle_disj_l1a with (B:=B).
  eauto.
Qed.

Theorem inversion_seqle_disj_l1b_mid:
  forall (n : nat) (f : frame) (g l1 l2 : context) (A B C : formula),
    seqle n f g (l1++f_disj A B :: l2) C -> seqle n f g (l1++ B :: l2) C.
Proof.
  intros.
  eapply exchange_seqle_l1_to_mid.
  eapply inversion_seqle_disj_l1b with (A:=A).
  eauto.
Qed.
