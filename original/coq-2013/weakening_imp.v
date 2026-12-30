Require Export exchange.

(** weakening_imp.v
   - Author : Hyungchul Park
   
   weakening_imp means local weakening.
   Since formula B is more powerful than f_imp A B,
<<
    seq f g (f_imp A B::l) C
>>
   guarantees proof of
<<
    seq f g (B::l) C
>>
   *)
Theorem weakening_imp_seqn_l13:
  forall (n:nat),
    (forall (f:frame) (g l:context) (A B C:formula),
      seqn n f g (f_imp A B::l) C ->
      seqle n f g (B::l) C) /\
    (forall (f:frame) (p g l:context) (A B C:formula),
      seqn n ((f_imp A B::p)::f) g l C ->
      seqle n ((B::p)::f) g l C).
Proof.
  eapply complete_nat_ind.
  
  split; intros;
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
    try solve [tac_IH];
    try solve [eapply exchange_seqle_l1_pred; tac_IH];
    try solve [eapply exchange_seqle_p_to_mid; tac_IH]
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
    try solve [tac_IH];
    try solve [eapply exchange_seqle_l3_pred_pred; tac_IH];
    try solve [eapply exchange_seqle_p_pred; tac_IH]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  eauto with arith.
Qed.




Theorem weakening_imp_seqle_l1:
  forall (n:nat) (f : frame) (g l : context) (A B C : formula),
    seqle n f g (f_imp A B :: l) C -> seqle n f g (B :: l) C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply weakening_imp_seqn_l13 with (A:=A).
  auto.
Qed.

Theorem weakening_imp_seqle_l3:
  forall (n:nat) (f : frame) (p g l : context) (A B C : formula),
    seqle n ((f_imp A B :: p) :: f) g l C -> seqle n ((B :: p) :: f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply seqle_le with (n:=H); [omega|].
  eapply weakening_imp_seqn_l13 with (A:=A).
  auto.
Qed.
