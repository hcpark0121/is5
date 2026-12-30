Require Export structural.
Require Import contraction.

(** properties.v
    
  - Author : Hyungchul Park
  Ltacs and theorems in this file help proving cut_elimination in cut_*.v files.
  Most of them are minor changes to the original structural properties. 
*)

(** easy contradiction where we have a hypothesis of the form l1++a::l2 = [] *)
Ltac contradict_list_nil :=
subst; match goal with
| H: ?l1++_::_ = [] |- _ => destruct l1; inversion H
end.

(** When we have seqle n f g l C, we have proof for seq f g l C.
   We already have seqle_seqn, seqn_seq theorems in sequent.v  *)
Theorem seqle_seq:
  forall (n:nat) (f:frame) (g l:context) (C:formula),
    seqle n f g l C -> seq f g l C.
Proof.
  intros.
  eapply seqle_seqn in H.
  destruct H as [m [H H1]].
  eapply seqn_seq in H1; auto.
Qed.

(** To prove the goal seqle which has n(size) as a undetermined term,
   we may use a hypothesis of seq form. *)
Ltac apply_seq_seqle H :=
  move_to_bottom H;
  match goal with
  | H:seq ?ff ?gg ?ll ?CC |- _ =>
    eapply seq_seqn in H;
    destruct H
  end;
  match goal with
  | H:seqn ?nn ?ff ?gg ?ll ?CC |- _ =>
    eapply seqn_seqle with (m:=nn) in H; [|omega]
  end.

(** Before using apply_structural, this ltac apply seqle_le theorem to
   replace the derivation size value in order to match that of hypothesis seqle *)
Ltac apply_seqle_le_struct HH0:=
  move_to_bottom HH0;
  match goal with
  | H:seqle ?nn _ _ _ ?CC |- seqle ?mm _ _ _ ?CC =>
    eapply seqle_le with (n:=nn);
    [omega| apply_structural H]
  end.

(** Applies seqle_le theorem and tries to solve the goal based on pattern matching
*)
Ltac apply_seqle_le :=
  match goal with
  | H:seqle ?nn ?ff ?gg ?ll ?CC |-
    seqle ?mm ?ff ?gg ?ll ?CC =>
    eapply seqle_le with (n:=nn); [omega|apply H]
  | H:seqle ?nn ?ff ?gg (?AA::?BB::?ll) ?CC |-
    seqle ?mm ?ff ?gg (?BB::?AA::?ll) ?CC =>
    eapply seqle_le with (n:=nn); [omega|apply_structural H]
  | H:seqle ?nn ?ff (?AA::?BB::?gg) ?ll ?CC |-
    seqle ?mm ?ff (?BB::?AA::?gg) ?ll ?CC =>
    eapply seqle_le with (n:=nn); [omega|apply_structural H]
  | H:seqle ?nn (?pp1::?pp2::?ff) ?gg ?ll ?CC |-
    seqle ?mm (?pp2::?pp1::?ff) ?gg ?ll ?CC =>
    eapply seqle_le with (n:=nn); [omega|apply_structural H]
end.

(** extra properties. They are all from properties which are already proved, but in
   different forms.
   weakening_disj ..., inversion_box_r are newly proved properties.
*)
Theorem inversion_seqle_conj_l2_mid:
  forall (n:nat) (f:frame) (g1 g2 l:context) (A B C:formula),
    seqle n f (g1++f_conj A B::g2) l C -> seqle n f (g1++A::B::g2) l C.
Proof.
  intros.
  assert (seqle n f (A::B::g1++g2) l C).
  eapply inversion_seqle_conj_l2.
  apply_structural H.
  apply_structural H0.
Qed.

Theorem inversion_seqle_conj_l3_mid_mid:
  forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seqle n (f1++(p1++f_conj A B::p2)::f2) g l C ->
    seqle n (f1++(p1++A::B::p2)::f2) g l C.
Proof.
  intros.
  assert (seqle n ((p1++f_conj A B::p2)::f1++f2) g l C).
  apply_structural H.
  eapply inversion_seqle_conj_l3_mid in H0.
  apply_structural H0.
Qed.

Theorem inversion_seqle_conj_ra:
  forall (n:nat) (f:frame) (g l:context) (A B:formula),
    seqle n f g l (f_conj A B) ->
    seqle n f g l A.
Proof.
  intros.
  eapply seqle_seqn in H; destruct H as [m [H1 H2]].
  eapply seqle_le with (n:=m); [omega|].
  eapply inversion_seqn_conj_r with (B:=B).
  auto.
Qed.

Theorem inversion_seqle_conj_rb:
  forall (n:nat) (f:frame) (g l:context) (A B:formula),
    seqle n f g l (f_conj A B) ->
    seqle n f g l B.
Proof.
  intros.
  eapply seqle_seqn in H; destruct H as [m [H1 H2]].
  eapply seqle_le with (n:=m); [omega|].
  eapply inversion_seqn_conj_r with (A:=A).
  auto.
Qed.

Theorem inversion_seqle_disj_l1a_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqle n f g (l1++f_disj A B::l2) C ->
    seqle n f g (l1++A::l2) C.
Proof.
  intros.
  assert (seqle n f g (A::l1++l2) C).
  apply inversion_seqle_disj_l1a with (B:=B).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem inversion_seqle_disj_l1b_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqle n f g (l1++f_disj A B::l2) C ->
    seqle n f g (l1++B::l2) C.
Proof.
  intros.
  assert (seqle n f g (B::l1++l2) C).
  apply inversion_seqle_disj_l1b with (A:=A).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem inversion_seqle_disj_l3a_mid_mid:
  forall (n:nat) (f1 f2:frame) (g l p1 p2:context) (A B C:formula),
    seqle n (f1++(p1++f_disj A B::p2)::f2) g l C ->
    seqle n (f1++(p1++A::p2)::f2) g l C.
Proof.
  intros.
  assert (seqle n ((A::p1++p2)::f1++f2) g l C).
  eapply inversion_seqle_disj_l3a with (B:=B).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem inversion_seqle_disj_l3b_mid_mid:
  forall (n:nat) (f1 f2:frame) (g l p1 p2:context) (A B C:formula),
    seqle n (f1++(p1++f_disj A B::p2)::f2) g l C ->
    seqle n (f1++(p1++B::p2)::f2) g l C.
Proof.
  intros.
  assert (seqle n ((B::p1++p2)::f1++f2) g l C).
  eapply inversion_seqle_disj_l3b with (A:=A).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem weakening_imp_seqle_l1_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqle n f g (l1++f_imp A B::l2) C ->
    seqle n f g (l1++B::l2) C.
Proof.
  intros.
  assert (seqle n f g (B::l1++l2) C).
  eapply weakening_imp_seqle_l1 with (A:=A).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem weakening_imp_seqle_l3_mid_mid:
  forall (n:nat) (f1 f2:frame) (g l p1 p2:context) (A B C:formula),
    seqle n (f1++(p1++f_imp A B::p2)::f2) g l C ->
    seqle n (f1++(p1++B::p2)::f2) g l C.
Proof.
  intros.
  assert (seqle n ((B::p1++p2)::f1++f2) g l C).
  eapply weakening_imp_seqle_l3 with (A:=A).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem weakening_imp_seqle_l3_mid:
  forall (n:nat) (f2:frame) (g l p1 p2:context) (A B C:formula),
    seqle n ((p1++f_imp A B::p2)::f2) g l C ->
    seqle n ((p1++B::p2)::f2) g l C.
Proof.
  intros.
  assert (seqle n ((B::p1++p2)::f2) g l C).
  eapply weakening_imp_seqle_l3 with (A:=A).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem inversion_seqle_box_l1_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqle n f g (l1++f_box A::l2) C ->
    seqle n f (A::g) (l1++l2) C.
Proof.
  intros.
  eapply inversion_seqle_box_l1.
  apply_structural H.
Qed.

Theorem inversion_seqle_box_l2_mid:
  forall (n:nat) (f:frame) (l g1 g2:context) (A C:formula),
    seqle n f (g1++f_box A::g2) l C ->
    seqle n f (A::g1++g2) l C.
Proof.
  intros.
  eapply inversion_seqle_box_l2.
  apply_structural H.
Qed.

Theorem inversion_seqle_box_l3_mid:
  forall (n:nat) (f1 f2:frame) (g l p1 p2:context) (A C:formula),
    seqle n (f1++(p1++f_box A::p2)::f2) g l C ->
    seqle n (f1++(p1++p2)::f2) (A::g) l C.
Proof.
  intros.
  eapply inversion_seqle_box_l2.
  apply_structural H.
Qed.

Theorem inversion_seqle_dia_l1_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqle n f g (l1++f_dia A::l2) C ->
    seqle n ([A]::f) g (l1++l2) C.
Proof.
  intros.
  eapply inversion_seqle_dia_l1.
  apply_structural H.
Qed.

Theorem inversion_seqle_dia_l2_mid:
  forall (n:nat) (f:frame) (l g1 g2:context) (A C:formula),
    seqle n f (g1++f_dia A::g2) l C ->
    seqle n ([A]::f) (g1++g2) l C.
Proof.
  intros.
  eapply inversion_seqle_dia_l2.
  apply_structural H.
Qed.

Theorem inversion_seqle_dia_l3_mid:
  forall (n:nat) (f1 f2:frame) (g l p1 p2:context) (A C:formula),
    seqle n (f1++(p1++f_dia A::p2)::f2) g l C ->
    seqle n ([A]::f1++(p1++p2)::f2) g l C.
Proof.
  intros.
  assert (seqle n ([A]::(p1++p2)::f1++f2) g l C).
  eapply inversion_seqle_dia_l3.
  apply_structural H.
  apply_structural H0.
Qed.

Theorem inversion_seqle_disj_l3a_mid:
  forall (n:nat) (f2:frame) (g l p1 p2:context) (A B C:formula),
    seqle n ((p1++f_disj A B::p2)::f2) g l C ->
    seqle n ((p1++A::p2)::f2) g l C.
Proof.
  intros.
  assert (seqle n ((A::p1++p2)::f2) g l C).
  eapply inversion_seqle_disj_l3a with (B:=B).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem inversion_seqle_disj_l3b_mid:
  forall (n:nat) (f2:frame) (g l p1 p2:context) (A B C:formula),
    seqle n ((p1++f_disj A B::p2)::f2) g l C ->
    seqle n ((p1++B::p2)::f2) g l C.
Proof.
  intros.
  assert (seqle n ((B::p1++p2)::f2) g l C).
  eapply inversion_seqle_disj_l3b with (A:=A).
  apply_structural H.
  apply_structural H0.
Qed.

Theorem weakening_disj_seqle_l2a :
  forall (n:nat),
    (forall (f:frame) (g l:context) (A B C:formula),
    seqle n f (f_disj A B::g) l C ->
    seqle n f (A::g) l C) /\ True.
Proof.
  eapply complete_nat_ind.

  split; auto; intros.
  inversion H;
  repeat list_eq_mismatch_analysis;
  try contradict_plus_eq_O;
  try solve [try_seqle].

  split; auto; intros.
  rename H into IH.
  rename H0 into H.

  inversion H;
  repeat list_eq_mismatch_analysis;
  try solve [try_seqle];
  let tac1 :=
    idtac; norm_list;
    eapply IH with (B:=B); [omega|apply_structural H]
  in
  let tac :=
    idtac; first [tac1|apply_seqle_le]
  in
    tryall_seqle_constr tac tac.

  eapply IH with (B:=B0) in H1; [|omega].
  eapply seqle_le with (n:=n1); [omega|].
  apply_structural H1.

  eapply IH with (B:=B0) in H1; [|omega].
  eapply seqle_le with (n:=n1); [omega|].
  apply_structural H1.

  eapply exchange_seqle_l2_pred in H0.
  eapply IH in H0; [|omega].
  try_seqle.
  apply_structural H0.

  eapply exchange_seqle_l2_pred in H3.
  eapply IH in H3; [|omega].
  try_seqle; norm_list.
  apply_structural H0.

  eapply exchange_seqle_l2_pred in H0.
  eapply IH in H0; [|omega].
  try_seqle; norm_list.
  apply_structural H0.
Qed.

Theorem weakening_disj_seqle_l2b :
  forall (n:nat),
    (forall (f:frame) (g l:context) (A B C:formula),
    seqle n f (f_disj A B::g) l C ->
    seqle n f (B::g) l C) /\ True.
Proof.
  eapply complete_nat_ind.

  split; auto; intros.
  inversion H;
  repeat list_eq_mismatch_analysis;
  try contradict_plus_eq_O;
  try solve [try_seqle].

  split; auto; intros.
  rename H into IH.
  rename H0 into H.

  inversion H;
  repeat list_eq_mismatch_analysis;
  try solve [try_seqle];
  let tac1 :=
    idtac; norm_list;
    eapply IH with (A:=A); [omega|apply_structural H]
  in
  let tac :=
    idtac; first [tac1|apply_seqle_le]
  in
    tryall_seqle_constr tac tac.

  eapply IH in H4; [|omega].
  eapply seqle_le with (n:=n2); [omega|].
  apply_structural H4.

  eapply IH in H4; [|omega].
  eapply seqle_le with (n:=n2); [omega|].
  apply_structural H4.

  eapply exchange_seqle_l2_pred in H0.
  eapply IH in H0; [|omega].
  try_seqle.
  apply_structural H0.

  eapply exchange_seqle_l2_pred in H3.
  eapply IH in H3; [|omega].
  try_seqle; norm_list.
  apply_structural H0.

  eapply exchange_seqle_l2_pred in H0.
  eapply IH in H0; [|omega].
  try_seqle; norm_list.
  apply_structural H0.
Qed.

Theorem inversion_seqle_box_r :
  forall (n:nat),
    (forall (f:frame) (g l:context) (A:formula),
    seqle n f g l (f_box A) -> seqle n (l::f) g [] A) /\ True.
Proof.
  eapply complete_nat_ind.
  split; intros; auto.

  inversion H; 
  repeat list_eq_mismatch_analysis; subst;
  try contradict_list_nil; try contradict_plus_eq_O;
  try solve [try_seqle].

  intros; split; intros; auto.
  rename H into IH.
  rename H0 into H.

  inversion H; 
  repeat list_eq_mismatch_analysis; subst;
  try contradict_list_nil; try contradict_plus_eq_O;
  try solve [try_seqle];
  let tac1 :=
    idtac; norm_list;
    eapply IH; [omega|auto]
  in
  let tac2 :=
    idtac; solve [apply_structural H0| apply_structural H1]
  in
  let tac :=
    idtac; first [tac1|tac2]
  in
    tryall_seqle_constr tac tac.

  apply_seqle_le_struct H5.
  
  try_seqle; norm_list.
  assert (seqle n0 ((l1 ++ l2) :: [A0] :: f) g [] A).
  eapply IH; [omega|auto].
  apply_structural H1.
  
  try_seqle; norm_list.
  assert (seqle n0 (l :: [A0] :: f) (g1++g2) [] A).
  eapply IH; [omega|auto].
  apply_structural H1.

  try_seqle; norm_list.
  assert (seqle n0 (l :: [A0] :: f1 ++ (p1++p2) :: f2) g [] A).
  eapply IH; [omega|auto].
  apply_structural H1.
Qed.

Theorem exchange_seq_l1_pred :
  forall (f:frame) (g l:context) (A B C:formula),
    seq f g (A::B::l) C -> seq f g (B::A::l) C.
Proof.
  intros.
  apply_seq_seqle H.
  eapply seqle_seq.
  apply_structural H.
Qed.
