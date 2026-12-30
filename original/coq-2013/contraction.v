Require Export weakening_imp.
Require Export inversion.

(** contraction.v

   - Author : Hyungchul Park
   Contraction theorem consists of 5 sub theorems. In order to prove
   simultaenuously, I put theorems in conjunction under one (forall n:nat).
   
   contraction_l1 : contraction of two identical formulas in l1.
   contraction_l2 : contraction of two identical formulas in l2.
   contraction_l3 : contraction of two identical formulas in l3.
   contraction_pl : contraction of a context in frame which is the same as l1.
   contraction_pp : contraction of two identical contexts in frame.

   proof sketch
   - complete_nat_ind on (n:nat)
    * n = 0 : the hypothesis with 0 (seqle 0 ...) makes it easy to prove
    * n = S n
      for each of 5 theorems
      - inversion on proof of H:seqle n f g (A::A::l) C
        * apply seqle contstructor
          for each premise
          - apply one of IHs (induction hypotheses are also in 5 forms)
            * resulting goal requires structural modification(exchange, weakening, inversion)
              to be matched with those hypotheses resulting from inversion on H.

  In this coq file, I heavily used Hint and eauto tatics to automate structural modifications.
  But, it turns out to be slow and fail at many cases unless I specify with 'using ...' commands.
  In structural.v, Theorem structural was proved, which integrates all the structural properties.
  And the ltac apply_structural automates repeated application of strucutural properties.
*)

Hint Constructors seqle.

Hint Resolve inversion_seqle_conj_l1.
Hint Resolve inversion_seqle_conj_l2.
Hint Resolve inversion_seqle_conj_l3.

Hint Resolve inversion_seqle_disj_l1a.
Hint Resolve inversion_seqle_disj_l1b.
Hint Resolve inversion_seqle_disj_l3a.
Hint Resolve inversion_seqle_disj_l3b.

Hint Resolve inversion_seqle_box_l1.
Hint Resolve inversion_seqle_box_l2.
Hint Resolve inversion_seqle_box_l3.

Hint Resolve inversion_seqle_dia_l1.
Hint Resolve inversion_seqle_dia_l2.
Hint Resolve inversion_seqle_dia_l3.

Hint Resolve weakening_imp_seqle_l1.
Hint Resolve weakening_imp_seqle_l3.

  
Theorem contraction:
  forall n:nat,
    (forall (f:frame) (g l:context) (A C:formula),
      seqle n f g (A::A::l) C -> seqle n f g (A::l) C) /\
    (forall (f:frame) (g l:context) (A C:formula),
      seqle n f (A::A::g) l C -> seqle n f (A::g) l C) /\
    (forall (f:frame) (p g l:context) (A C:formula),
      seqle n ((A::A::p)::f) g l C -> seqle n ((A::p)::f) g l C) /\
    (forall (f:frame) (p g l:context) (C:formula),
      seqle n (p::p::f) g l C -> seqle n (p::f) g l C) /\
    (forall (f:frame) (g l:context) (C:formula),
      seqle n (l::f) g l C -> seqle n f g l C).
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

  (** destructing IH into elementary IH *)
  assert (forall (m:nat) (f : frame) (g l : context) (A C : formula),
    m<n -> seqle m f g (A :: A :: l) C -> seqle m f g (A :: l) C) as IH1.
    intros.
    pose proof (H m H0); destruct_conjs.
    eapply H2; auto.

  assert (forall (m:nat) (f : frame) (g l : context) (A C : formula),
    m<n -> seqle m f (A :: A :: g) l C -> seqle m f (A :: g) l C) as IH2.
    intros.
    pose proof (H m H0); destruct_conjs.
    eapply H3; auto.

  assert (forall (m:nat) (f : frame) (p g l : context) (A C : formula),
    m<n -> seqle m ((A :: A :: p) :: f) g l C -> seqle m ((A :: p) :: f) g l C) as IH3.
    intros.
    pose proof (H m H0); destruct_conjs.
    eapply H4; auto.

  assert (forall (m:nat) (f : frame) (p g l : context) (C : formula),
    m<n -> seqle m (p :: p :: f) g l C -> seqle m (p :: f) g l C) as IH4.
    intros.
    pose proof (H m H0); destruct_conjs.
    eapply H5; auto.

  assert (forall (m:nat) (f : frame) (g l : context) (C : formula),
    m<n -> seqle m (l :: f) g l C -> seqle m f g l C) as IH5.
    intros.
    pose proof (H m H0); destruct_conjs.
    eapply H6; auto.
  
  clear H.

  repeat split; intros.
  
SCase "contraction_l1".
  inversion H; subst;
  repeat list_eq_mismatch_analysis;

  let tac:=
    norm_list; 
    eapply IH1; [omega|auto]
  in
  tryall_seqle_constr tac tac.

  SSCase "conj_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|].
  eapply exchange_seqle_l1_pred2.
  eapply IH1; [omega|].
  eauto using inversion_seqle_disj_l1a, exchange_seqle_l1_pred2, exchange_seqle_l1_pred.

  SSCase "conj_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|].
  eapply exchange_seqle_l1_pred2.
  eapply IH1; [omega|].
  eauto using inversion_seqle_disj_l1a, exchange_seqle_l1_pred2, exchange_seqle_l1_pred.
  
  SSCase "dijs_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|];
  eauto using inversion_seqle_disj_l1a, exchange_seqle_l1_pred.
  eapply IH1; [omega|];
  eauto using inversion_seqle_disj_l1a, exchange_seqle_l1_pred.

  SSCase "dijs_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|];
  eauto using inversion_seqle_disj_l1a, exchange_seqle_l1_pred.
  eapply IH1; [omega|];
  eauto using inversion_seqle_disj_l1a, exchange_seqle_l1_pred.

  SSCase "dijs_l2a".
  try_seqle; norm_list.
  eapply exchange_seqle_l1_pred.
  eapply IH1; [omega|].
  eauto using exchange_seqle_l1_pred2.
  eapply exchange_seqle_l1_pred.
  eapply IH1; [omega|].
  eauto using exchange_seqle_l1_pred2.

  SSCase "imp_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto].
  eapply IH1; [omega|].
  eauto using weakening_imp_seqle_l1, exchange_seqle_l1_pred.

  SSCase "imp_l1".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto].
  eapply IH1; [omega|].
  eauto using weakening_imp_seqle_l1, exchange_seqle_l1_pred.

  SSCase "imp_l2a".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto].
  eapply exchange_seqle_l1_pred.
  eapply IH1; [omega|eauto].

  SSCase "imp_l2b".
  try_seqle_b; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH3; [omega|].
  eauto using exchange_seqle_p_to_begin.
  eapply IH1; [omega|eauto].

  SSCase "imp_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH3; [omega|].
  eauto using exchange_seqle_p_to_begin.
  eapply IH1; [omega|eauto].

  SSCase "imp_r".
  try_seqle; norm_list.
  eapply exchange_seqle_l1_pred.
  eapply IH1; [omega|eauto].

  SSCase "box_l1".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eauto using inversion_seqle_box_l1.

  SSCase "box_l1".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eauto using inversion_seqle_box_l1.

  SSCase "box_r".
  try_seqle; norm_list.
  eapply IH3; [omega|eauto].

  SSCase "dia_l1".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eauto using inversion_seqle_dia_l1.

  SSCase "dia_l1".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eauto using inversion_seqle_dia_l1.

  SSCase "dia_rb".
  try_seqle_b; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH3; [omega|eauto].

SCase "contraction_l2".
  inversion H; subst;
  repeat list_eq_mismatch_analysis;
  let tac:=
    norm_list; auto;
    eapply IH2; [omega|auto]
  in
  tryall_seqle_constr tac tac.

  SSCase "conj_l2".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eapply exchange_seqle_l2_pred2.
  eapply IH2; [omega|].
  eauto using inversion_seqle_conj_l2, exchange_seqle_l2_pred2, exchange_seqle_l2_pred.

  SSCase "conj_l2".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eapply exchange_seqle_l2_pred2.
  eapply IH2; [omega|].
  eauto using inversion_seqle_conj_l2, exchange_seqle_l2_pred2, exchange_seqle_l2_pred.

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|].
  eauto using exchange_seqle_l2_pred2, inversion_seqle_box_l1.

  SSCase "box_l2".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|].
  eauto using exchange_seqle_l2_pred2, inversion_seqle_box_l1.

  SSCase "box_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_l2_pred.
  eapply IH2; [omega|].
  eauto using exchange_seqle_l2_pred2, inversion_seqle_box_l3.

  SSCase "dia_l2".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eauto using inversion_seqle_dia_l2.

  SSCase "dia_l2".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eauto using inversion_seqle_dia_l2.

SCase "contraction_l3".
  inversion H; subst;
  repeat list_eq_mismatch_analysis;
  let tac:=
    norm_list; auto;
    eapply IH3; [omega|auto]
  in
  tryall_seqle_constr tac tac.

  SSCase "conj_l3".
  try_seqle; norm_list.
  eapply IH3; [omega|].
  eapply exchange_seqle_l3_pred_pred2.
  eapply IH3; [omega|].
  eauto using inversion_seqle_conj_l3, exchange_seqle_l3_pred_pred2.

  SSCase "conj_l3".
  try_seqle; norm_list.
  eapply IH3; [omega|].
  eapply exchange_seqle_l3_pred_pred2.
  eapply IH3; [omega|].
  eauto using inversion_seqle_conj_l3, exchange_seqle_l3_pred_pred2.

  SSCase "disj_l2b".
  try_seqle_b; norm_list.
  eapply exchange_seqle_l3_pred_pred.
  eapply IH3; [omega|].
  eauto using exchange_seqle_l3_pred_pred2.
  eapply exchange_seqle_l3_pred_pred.
  eapply IH3; [omega|].
  eauto using exchange_seqle_l3_pred_pred2.

  SSCase "disj_l3".
  try_seqle; norm_list.
  eapply IH3; [omega|].
  eapply inversion_seqle_disj_l3a with (B:=B).
  eapply exchange_seqle_l3_pred_pred.
  apply H1.
  eapply IH3; [omega|].
  eapply inversion_seqle_disj_l3b with (A:=A0).
  eapply exchange_seqle_l3_pred_pred.
  apply H3.

  SSCase "disj_l3".
  try_seqle; norm_list.
  eapply IH3; [omega|].
  eapply inversion_seqle_disj_l3a with (B:=B).
  apply H1.
  eapply IH3; [omega|].
  eapply inversion_seqle_disj_l3b with (A:=A0).
  apply H3.

  SSCase "imp_l2b".
  try_seqle_b; norm_list.
  eapply IH1; [omega|eauto].
  eapply exchange_seqle_l3_pred_pred.
  eapply IH3; [omega|eauto].

  SSCase "imp_l3".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto].
  eapply IH3; [omega|].
  eauto using weakening_imp_seqle_l3, exchange_seqle_p_pred.

  SSCase "imp_l3".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto].
  eapply IH3; [omega|].
  eauto using weakening_imp_seqle_l3, exchange_seqle_p_pred.

  SSCase "imp_l3".
  try_seqle; norm_list.
  eapply IH1; [omega|eauto].
  eapply IH3; [omega|].
  eauto using weakening_imp_seqle_l3, exchange_seqle_p_pred.

  SSCase "box_l3".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eauto using inversion_seqle_box_l3.

  SSCase "box_l3".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eauto using inversion_seqle_box_l3.

  SSCase "box_r".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH3; [omega|].
  eauto using exchange_seqle_p_pred.

  SSCase "dia_l1".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH3; [omega|].
  eauto using exchange_seqle_p_pred.

  SSCase "dia_l2".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH3; [omega|].
  eauto using exchange_seqle_p_pred.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply exchange_seqle_p_pred2.
  eauto using inversion_seqle_dia_l3, exchange_seqle_p_pred.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply exchange_seqle_p_pred2.
  eauto using inversion_seqle_dia_l3, exchange_seqle_p_pred.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH3; [omega|].
  eauto using inversion_seqle_dia_l3, exchange_seqle_p_pred.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH3; [omega|].
  eauto using inversion_seqle_dia_l3, exchange_seqle_p_pred.

  SSCase "dia_r".
  try_seqle_b; norm_list.
  eapply IH1; [omega|eauto].

SCase "contraction_pl".
  inversion H; subst;
  repeat list_eq_mismatch_analysis;
  let tac:=
    norm_list; auto;
    eapply IH4; [omega|auto]
  in
  tryall_seqle_constr tac tac.

  Hint Resolve exchange_seqle_p_pred.

  SSCase "conj_l3".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.
  rewrite app_comm_cons.
  eapply exchange_seqle_l3_pred_to_mid.
  norm_list.
  eapply exchange_seqle_l3_pred_pred.
  eapply inversion_seqle_conj_l3.
  eapply exchange_seqle_l3_pred_to_begin.
  eauto.

  SSCase "conj_l3".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.
  rewrite app_comm_cons.
  eapply exchange_seqle_l3_pred_to_mid.
  norm_list.
  eapply exchange_seqle_l3_pred_pred.
  eapply inversion_seqle_conj_l3.
  eapply exchange_seqle_l3_pred_to_begin.
  eauto.
  
  SSCase "disj_l2b".
  try_seqle_b; norm_list.
  eapply IH4; [omega|].
  eapply weakening_seqle_l3.
  eauto.
  eapply IH4; [omega|].
  eapply weakening_seqle_l3.
  eauto.

  SSCase "disj_l2b".
  try_seqle_b; norm_list.
  eapply IH4; [omega|].
  eapply weakening_seqle_l3.
  eauto.
  eapply IH4; [omega|].
  eapply weakening_seqle_l3.
  eauto.

  SSCase "disj_l3".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.
  eapply inversion_seqle_disj_l3a with (A:=A) (B:=B).
  eapply exchange_seqle_l3_pred_to_begin.
  eauto.
  eapply IH4; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.
  eapply inversion_seqle_disj_l3b with (A:=A) (B:=B).
  eapply exchange_seqle_l3_pred_to_begin.
  eauto.

  SSCase "disj_l3".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.
  eapply inversion_seqle_disj_l3a with (A:=A) (B:=B).
  eapply exchange_seqle_l3_pred_to_begin.
  eauto.
  eapply IH4; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.
  eapply inversion_seqle_disj_l3b with (A:=A) (B:=B).
  eapply exchange_seqle_l3_pred_to_begin.
  eauto.

  SSCase "imp_l2b".
  try_seqle_b; norm_list.
  eapply IH5; [omega|eauto].
  eapply IH4; [omega|].
  eapply weakening_seqle_l3; eapply exchange_seqle_p_pred.
  auto.

  SSCase "imp_l2b".
  try_seqle_b; norm_list.
  eapply IH5; [omega|eauto].
  eapply IH4; [omega|].
  eapply weakening_seqle_l3; eapply exchange_seqle_p_pred.
  auto.

  SSCase "imp_l3".
  try_seqle; norm_list.
  eapply IH5; [omega|eauto].
  eapply IH4; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.  
  eapply weakening_imp_seqle_l3 with (A:=A).
  eapply exchange_seqle_l3_pred_to_begin.
  eauto using exchange_seqle_p_pred.

  SSCase "imp_l3".
  try_seqle; norm_list.
  eapply IH5; [omega|eauto].
  eapply IH4; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.  
  eapply weakening_imp_seqle_l3 with (A:=A).
  eapply exchange_seqle_l3_pred_to_begin.
  eauto using exchange_seqle_p_pred.
  
  Hint Resolve exchange_seqle_l3_pred_to_begin.
  Hint Resolve exchange_seqle_l3_pred_to_mid.

  SSCase "box_l3".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eapply IH4; [omega|].
  eapply inversion_seqle_box_l3.
  eapply exchange_seqle_l3_pred_to_begin.
  eapply exchange_seqle_p_pred.
  auto.

  SSCase "box_l3".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eapply IH4; [omega|].
  eapply inversion_seqle_box_l3.
  eapply exchange_seqle_l3_pred_to_begin.
  auto.

  SSCase "box_r".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH4; [omega|eauto].

  SSCase "dia_l1".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH4; [omega|eauto].

  SSCase "dia_l2".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH4; [omega|eauto].

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply exchange_seqle_p_pred2.
  eapply IH4; [omega|].
  eapply exchange_seqle_p_pred2.
  eapply inversion_seqle_dia_l3.
  eapply exchange_seqle_p_pred.
  auto.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply exchange_seqle_p_pred2.
  eapply IH4; [omega|].
  eapply exchange_seqle_p_pred2.
  eapply inversion_seqle_dia_l3; eapply exchange_seqle_p_pred.
  auto.

  SSCase "dia_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_pred.
  eapply IH4; [omega|].
  eapply exchange_seqle_p_pred2.
  eauto.

  SSCase "dia_rb".
  try_seqle_b; norm_list.
  eapply IH5; [omega|eauto].

  SSCase "dia_rb".
  try_seqle_b; norm_list.
  eapply IH5; [omega|eauto].

SCase "contraction_pp".
  inversion H; subst;
  repeat list_eq_mismatch_analysis;
  let tac:=
    norm_list;
    try solve [eapply IH4; [omega|auto]];
    try solve [eapply IH5; [omega|auto]]
  in
  tryall_seqle_constr tac tac.

  SSCase "conj_l1".
  try_seqle; norm_list.
  eapply IH5; [omega|].
  eapply inversion_seqle_conj_l3_mid.
  eauto.

  SSCase "conj_l1".
  try_seqle; norm_list.
  eapply IH5; [omega|].
  eapply inversion_seqle_conj_l1_mid.
  eauto.

  SSCase "disj_l1".
  try_seqle; norm_list.
  eapply IH5; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.
  eapply inversion_seqle_disj_l3a with (B:=B).
  eauto.
  eapply IH5; [omega|].
  eapply exchange_seqle_l3_pred_to_mid.
  eapply inversion_seqle_disj_l3b with (A:=A).
  eauto.

  SSCase "disj_l2a".
  try_seqle; norm_list.
  eapply IH5; [omega|].
  eapply weakening_seqle_l3.
  eauto.
  eapply IH5; [omega|].
  eapply weakening_seqle_l3.
  eauto.

  SSCase "disj_l2a".
  try_seqle; norm_list.
  eapply IH5; [omega|].
  eapply weakening_seqle_l1.
  eauto.
  eapply IH5; [omega|].
  eapply weakening_seqle_l1.
  eauto.

  SSCase "disj_l1".
  try_seqle; norm_list.
  eapply IH5; [omega|eauto using inversion_seqle_disj_l1a_mid].
  eapply IH5; [omega|eauto using inversion_seqle_disj_l1b_mid].

  SSCase "imp_l1".
  try_seqle; norm_list.
  eapply IH5; [omega|eauto].
  eapply IH5; [omega|].
  eapply exchange_seqle_l3_pred_to_mid;
  eapply weakening_imp_seqle_l3.
  eauto.

  SSCase "imp_l2a".
  try_seqle; norm_list.
  eapply IH5; [omega|eauto].
  eapply IH5; [omega|].
  eapply weakening_seqle_l3.
  eauto.

  SSCase "imp_l2a".
  try_seqle; norm_list.
  eapply IH5; [omega|eauto].
  eapply IH5; [omega|].
  eapply weakening_seqle_l1.
  eauto.

  SSCase "imp_l2b".
  try_seqle_b; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH4; [omega|eauto].
  rewrite app_comm_cons; eauto.
  eapply IH5; [omega|eauto].

  SSCase "imp_l2b".
  try_seqle; norm_list.
  eapply IH5; [omega|eauto].
  eapply IH5; [omega|].
  eauto using exchange_seqle_l1_to_mid, weakening_imp_seqle_l1.

  SSCase "imp_l3".
  try_seqle; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH4; [omega|eauto].
  rewrite app_comm_cons; eauto.
  eapply IH5; [omega|eauto].

  SSCase "imp_r".
  try_seqle; norm_list.
  eapply IH5; [omega|].
  eapply weakening_seqle_l3; auto.

  SSCase "box_l1".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eapply IH5; [omega|].
  eapply inversion_seqle_box_l3.
  eapply exchange_seqle_l3_pred_to_begin.
  eauto.

  SSCase "box_l3".
  try_seqle; norm_list.
  eapply IH2; [omega|].
  eapply IH5; [omega|].
  eapply inversion_seqle_box_l1.
  eauto.

  SSCase "dia_l1".
  try_seqle; norm_list.
  eapply IH5; [omega|].
  eapply exchange_seqle_p_pred.
  eapply IH4; [omega|].
  do 2 eapply exchange_seqle_p_pred2.
  eapply inversion_seqle_dia_l3.
  eauto.  

  SSCase "dia_l2".
  try_seqle; norm_list.
  eapply IH4; [omega|].
  eapply IH5; [omega|].
  do 2 eapply exchange_seqle_p_pred2.
  eauto.

  SSCase "dia_rb".
  try_seqle_b; norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply IH4; [omega|eauto].
  rewrite app_comm_cons; eauto.
Qed.



Theorem contraction_l1:
  forall (n:nat) (f:frame) (g l:context) (A C:formula),
    seqle n f g (A::A::l) C -> seqle n f g (A::l) C.
Proof.
  eapply contraction.
Qed.

Theorem contraction_l2:
  forall (n:nat) (f:frame) (g l:context) (A C:formula),
    seqle n f (A::A::g) l C -> seqle n f (A::g) l C.
Proof.
  eapply contraction.
Qed.

Theorem contraction_l3:
  forall (n:nat) (f:frame) (p g l:context) (A C:formula),
    seqle n ((A::A::p)::f) g l C -> seqle n ((A::p)::f) g l C.
Proof.
  eapply contraction.
Qed.

Theorem contraction_pp:
  forall (n:nat) (f:frame) (p g l:context) (C:formula),
    seqle n (p::p::f) g l C -> seqle n (p::f) g l C.
Proof.
  intros.
  eapply contraction with (p:=p); auto.
Qed.

Theorem contraction_pl:
  forall (n:nat) (f:frame) (p g l:context) (C:formula),  
    seqle n (l::f) g l C -> seqle n f g l C.
Proof.
  intros.
  eapply contraction with (l:=l); auto.
Qed.
