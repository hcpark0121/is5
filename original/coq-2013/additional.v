Require Import structural.
Require Import contraction.
Require Import inversion.
Require Import exchange.
Require Import weakening_imp.
Require Import properties.

Theorem inversion_seqle_imp_r :
  forall (n:nat),
    (forall (f:frame) (g l:context) (A B:formula),
    seqle n f g l (f_imp A B) -> seqle n f g (A::l) B) /\ True.
Proof.
  eapply complete_nat_ind.
  split; auto; intros.

  inversion H; subst;
  auto; contradict_plus_eq_O;
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqle_constr auto auto.

  intros; split; auto; intros.

  let tac_IH :=
    eapply H; [omega|auto]
  in
  let tac :=
    norm_list;
    try solve [tac_IH]
  in
    inversion H0; subst;
    repeat list_eq_mismatch_analysis;
    tryall_seqle_constr tac tac.

  try_seqle.
  eapply exchange_seqle_l1_pred;
  eapply H; [omega|auto].
  eapply exchange_seqle_l1_pred;
  eapply H; [omega|auto].

  try_seqle; norm_list.
  apply_structural H1.
  eapply H; [omega|auto].

  try_seqle; norm_list.
  apply_structural H1.
  eapply exchange_seqle_l1_pred;
  eapply H; [omega|auto].

  try_seqle_b; norm_list.
  apply_structural H1.
  eapply H; [omega|auto].

  try_seqle; norm_list.
  apply_structural H1.
  eapply H; [omega|auto].

  apply_seqle_le_struct H6.
Qed.


