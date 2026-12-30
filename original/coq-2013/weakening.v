Require Export exchange.

(** weakening.v
   - Author : Hyungchul Park

   Weakening theorems are all alike as those exchange theorems do 
   We have a similar naming convention here

<<
  weakening_(seq|seqn|seqle)_(l1|l2|l3|p)(_(mid|pred|to_mid|to_pred|pred_pred))?
>>
   We have a typical form of proof here.

<<
  let tac :=
    norm_list;
    try solve [eapply IH1 with (A:=A); [omega|auto]];
    try solve [eapply IH2 with (A:=A); [omega|auto]];
    try solve [
      eapply exchange_seqn_l1_pred;
      eapply IH1 with (A:=A); [omega|auto]]
  in
  inversion H; subst;
  tryall_seqn_constr tac tac.
>>
  the proof of weakening is like this:
  - apply complete_nat_ind first. then we have one terminal case and one non-terminal case.
  - For the terminal case, it's is to solve.
  - In the non-terminal case, we use induction hypothesis(IH).
    Before applying IH, we apply constructor fisrt. Applying constructor reduces the derivation
    size of the goal which allows us to apply IH. Use tryall_seqn_constr ltac to automate applying
    constructor code.
  - Argument tac for tryall_seqn_constr solve the resulting goals by apply IH.
    Since the derivation size of the goal has been reduced, we may apply IH. Weakening IH will
    result in new goals which lacks of newly introduced formula such as A. Then the goals are like
    those hypotheses which were created by applying inversion on H. Since H doesn't have the formula
    A, the hypotheses match the goal and we are done solving.
*)

Theorem weakening_seqn_l13:
   forall (n:nat),
    (forall (f:frame) (g l:context) (A C:formula),
      seqn n f g l C -> seqn n f g (A::l) C) /\
    (forall (f:frame) (g l p:context) (A C:formula),
      seqn n (p::f) g l C -> seqn n ((A::p)::f) g l C).
Proof.
  eapply complete_nat_ind.
  split; intros.
  
  inversion H; subst;
  tryall_seqn_constr auto auto;
  contradict_plus_eq_O.

  inversion H; subst;
  tryall_seqn_constr auto auto;
  contradict_plus_eq_O.

  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqn_constr auto auto.

  intros.
  assert (forall (m:nat) (f : frame) (g l : context) (A C : formula),
      m<n -> seqn m f g l C -> seqn m f g (A :: l) C) as IH1.
  Case "proof of assertion".
    intros; eapply H; auto.
  assert (forall (m:nat) (f : frame) (g l p: context) (A C : formula),
      m<n -> seqn m (p :: f) g l C ->
      seqn m ((A :: p) :: f) g l C) as IH2.
  Case "proof of assertion".
    intros; eapply H; auto.
  clear H.
  
  split; intros.

  let tac :=
    norm_list;
    try solve [eapply IH1 with (A:=A); [omega|auto]];
    try solve [eapply IH2 with (A:=A); [omega|auto]];
    try solve [
      eapply exchange_seqn_l1_pred;
      eapply IH1 with (A:=A); [omega|auto]]
  in
  inversion H; subst;
  tryall_seqn_constr tac tac.
   
  Case "imp_l2b".
    try_seqn_b; norm_list.
    eapply exchange_seqn_p_to_mid.
    eapply IH2; [omega|auto].
    eapply exchange_seqn_p_to_mid; auto.
    eapply IH1; [omega|auto].

  Case "imp_l3".
    try_seqn; norm_list.
    eapply exchange_seqn_p_to_mid.
    eapply IH2; [omega|auto].
    eapply exchange_seqn_p_to_mid; auto.
    eapply IH1; [omega|auto].

  Case "dia_rb".
    try_seqn_b; norm_list.
    eapply exchange_seqn_p_to_mid.
    eapply IH2; [omega|auto].
    
  let tac :=
    norm_list;
    try solve [eapply IH1 with (A:=A); [omega|auto]];
    try solve [eapply IH2 with (A:=A); [omega|auto]];
    try solve [
      eapply exchange_seqn_l3_pred_pred;
      eapply IH2 with (A:=A); 
      [omega|auto]];
    try solve [
      eapply exchange_seqn_p_pred;
      eapply IH2 with (A:=A);
      [omega|eapply exchange_seqn_p_pred; auto]]
  in
  inversion H; subst;
  repeat list_eq_mismatch_analysis;
  tryall_seqn_constr tac tac.

Qed.

Theorem weakening_seqn_l2:
  forall (n:nat),
    (forall (f:frame) (g l:context) (A C:formula),
      seqn n f g l C -> seqn n f (A::g) l C) /\
    True.
Proof.
  eapply complete_nat_ind.

  split; intros; auto.

  inversion H; subst;
  tryall_seqn_constr auto auto;
  contradict_plus_eq_O.

  split; intros; auto.

  let tac :=
    norm_list;
    try solve [eapply H with (A:=A); [omega|auto]];
    try solve [
      eapply exchange_seqn_l2_pred;
      eapply H with (A:=A); [omega|auto]]
  in
  inversion H0; subst;
  tryall_seqn_constr tac tac.
Qed.

Theorem weakening_seqn_p:
  forall (n:nat),
    (forall (f:frame) (p g l:context) (C:formula),
      seqn n f g l C -> seqn n (p::f) g l C) /\
    True.
Proof.
  eapply complete_nat_ind.

  split; intros; auto.

  inversion H; subst;
  tryall_seqn_constr auto auto;
  contradict_plus_eq_O.

  split; intros; auto.

  let tac :=
    norm_list;
    try solve [eapply H with (p:=p); [omega|auto]];
    try solve [
      eapply exchange_seqn_p_pred;
      eapply H with (p:=p); [omega|auto]]
  in
  inversion H0; subst;
  tryall_seqn_constr tac tac.
Qed.

Theorem weakening_seqn_l1_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqn n f g (l1++l2) C -> seqn n f g (l1++A::l2) C.
Proof.
  intros.
  eapply exchange_seqn_l1_to_mid.
  eapply weakening_seqn_l13; auto.
Qed.

Theorem weakening_seqn_l2_mid:
  forall (n:nat) (f:frame) (l g1 g2:context) (A C:formula),
    seqn n f (g1++g2) l C -> seqn n f (g1++A::g2) l C.
Proof.
  intros.
  eapply exchange_seqn_l2_to_mid.
  eapply weakening_seqn_l2; auto.
Qed.

Theorem weakening_seqn_l3_mid:
  forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (A C:formula),
    seqn n (f1++(p1++p2)::f2) g l C -> seqn n (f1++(p1++A::p2)::f2) g l C.
Proof.
  intros.
  eapply exchange_seqn_p_to_mid.
  eapply exchange_seqn_l3_to_mid.
  eapply weakening_seqn_l13; auto.
Qed.

Theorem weakening_seqn_p_mid:
  forall (n:nat) (f1 f2:frame) (p g l:context) (C:formula),
    seqn n (f1++f2) g l C -> seqn n (f1++p::f2) g l C.
Proof.
  intros.
  eapply exchange_seqn_p_to_mid.
  eapply weakening_seqn_p.
  auto.
Qed.

Theorem weakening_seqle_l3:
  forall (n:nat) (f:frame) (p g l:context) (A C:formula),
    seqle n (p::f) g l C -> seqle n ((A::p)::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply weakening_seqn_l13 with (A:=A) in H1.
  eauto.
Qed.

Theorem weakening_seqle_l1:
  forall (n:nat) (f:frame) (g l:context) (A C:formula),
    seqle n f g l C -> seqle n f g (A::l) C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply weakening_seqn_l13 with (A:=A) in H1.
  eauto.
Qed.


Theorem weakening_seqle_l2:
  forall (n:nat) (f:frame) (g l:context) (A C:formula),
    seqle n f g l C -> seqle n f (A::g) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply weakening_seqn_l2 with (A:=A) in H1.
  eauto.
Qed.
  
Theorem weakening_seqle_l2_app_r:
  forall (g2:context) (n:nat) (f:frame) (g1 l:context) (C:formula),
    seqle n f g1 l C -> seqle n f (g1++g2) l C.
Proof.
  induction g2.
  intros.
  rewrite app_nil_r; auto.
  
  intros.
  eapply exchange_seqle_l2_to_mid.
  eapply weakening_seqle_l2.
  eauto.
Qed.

Theorem weakening_seqle_l1_app_r:
  forall (l2:context) (n:nat) (f:frame) (l1 g:context) (C:formula),
    seqle n f g l1 C -> seqle n f g (l1++l2) C.
Proof.
  induction l2.
  intros.
  rewrite app_nil_r; auto.
  
  intros.
  eapply exchange_seqle_l1_to_mid.
  eapply weakening_seqle_l1.
  eauto.
Qed.

Theorem weakening_seqle_l3_app_r:
  forall (pp:context) (n:nat) (f:frame) (p g l:context) (C:formula),
    seqle n (p::f) g l C -> seqle n ((p++pp)::f) g l C.
Proof.
  induction pp.
  simpl; intros.
  replace (p++[]) with p; [auto|norm_list; auto].
  rewrite app_nil_r; auto.

  simpl; intros.
  eapply exchange_seqle_l3_pred_to_mid.
  eapply weakening_seqle_l3.
  eapply IHpp; auto.
Qed.  

Theorem weakening_seqle_p:
  forall (n:nat) (f:frame) (p g l:context) (C:formula),
    seqle n f g l C -> seqle n (p::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H.
  destruct H as [m [Hm Hm1]].
  eapply weakening_seqn_p with (p:=p) in Hm1.
  eauto.
Qed.
 
Theorem weakening_seqle_p_app_r:
  forall (ff:frame) (n:nat) (f:frame) (g l:context) (C:formula),
    seqle n f g l C -> seqle n (f++ff) g l C.
Proof.
  induction ff.
  intros.
  rewrite app_nil_r; auto.

  simpl; intros.
  eapply exchange_seqle_p_to_mid.
  eapply weakening_seqle_p.
  eapply IHff.
  auto.
Qed.
