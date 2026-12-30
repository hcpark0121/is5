Require Export sequent.
Require Export Basic.

(** exchange.v

   - Author : Hyungchul Park
   There are various theorems which state exchange properties over formula, context.
   Those theorems are all alike in the sense that they show that
     proof of a seq assures another seq which has the same set of contexts but in different order.

   We have a convention of naming those theorems:
   - start with exchange_
   - the next part is the domain (seq, seqn or seqle)
   - the next part is target context or frame
   - we have optional info at the end
     * mid means we can exchange formulas in the middle
     * pred means we can exchange two formulas at the beginning
     * to_pred means we still can relocate a formula to the beginning of the list
     * , etc

<<
    exchange_(seq|seqn|seqle)_(l1|l2|l3|p)(_(mid|pred|to_mid|to_pred|pred_pred))?
>>
*)

Theorem exchange_seqn_p :
  forall (n:nat),
    (forall (f1 f2:frame) (p1 p2 g l:context) (C:formula),
      seqn n (f1++p1::p2::f2) g l C ->
      seqn n (f1++p2::p1::f2) g l C) /\
    True.
Proof.
  eapply complete_nat_ind.
  split; intros; auto.
  
  inversion H; subst; auto;
  contradict_plus_eq_O;
  tryall_seqn_constr auto auto.

  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqn_constr auto auto.

  intros; split; intros.
  assert (forall m : nat, m < n ->
       forall (f1 f2 : frame) (p1 p2 g l : context) (C : formula),
       seqn m (f1 ++ p1 :: p2 :: f2) g l C ->
       seqn m (f1 ++ p2 :: p1 :: f2) g l C) as IH.
  apply H.
  clear H.

  inversion H0; subst;
  tryall_seqn_constr auto auto;

  repeat list_eq_mismatch_analysis;

  norm_list; tryall_seqn_constr auto auto;

  let tac1 :=
    eapply IH; [lia|norm_list; auto]
  in
  let tac :=
    norm_list;
    match goal with
    | |- seqn _ ?ff _ _ _ => 
      rewrite_list ff [1,0,0,1] tac1
    end
  in
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqn_constr tac tac.

  auto.
Qed.

Theorem exchange_seqn_p_mid :
  forall (f2 f1 f3:frame) (n:nat) (p g l:context) (C:formula),
    (seqn n (f1++p::f2++f3) g l C -> seqn n (f1++f2++p::f3) g l C) /\
    (seqn n (f1++f2++p::f3) g l C -> seqn n (f1++p::f2++f3) g l C).
Proof.
  induction f2.
  simpl; auto.
  simpl; intros; split; intros.
  rewrite head_cons; rewrite app_assoc.
  eapply IHf2.
  norm_list; eapply exchange_seqn_p.
  auto.
  
  eapply exchange_seqn_p.
  rewrite head_cons; rewrite app_assoc.
  eapply IHf2.
  norm_list; auto.
Qed.

Theorem exchange_seqn_p_to_mid :
  forall (f1 f2:frame) (n:nat) (p g l:context) (C:formula),
    seqn n (p::f1++f2) g l C -> seqn n (f1++p::f2) g l C.
Proof.
  intros.
  rewrite <- app_nil_l with (l:=f1++p::f2).
  eapply exchange_seqn_p_mid.
  simpl; auto.
Qed.

Theorem exchange_seqn_p_to_begin :
  forall (f1 f2:frame) (n:nat) (p g l:context) (C:formula),
    seqn n (f1++p::f2) g l C -> seqn n (p::f1++f2) g l C.
Proof.
  intros.
  rewrite <- app_nil_l with (l:=p::f1++f2).
  eapply exchange_seqn_p_mid.
  simpl; auto.
Qed.

Theorem exchange_seqn_p_pred :
  forall (f:frame) (n:nat) (p1 p2 g l:context) (C:formula),
    seqn n (p1::p2::f) g l C -> seqn n (p2::p1::f) g l C.
Proof.
  intros.
  rewrite head_cons with (a:=p1).
  eapply exchange_seqn_p_to_begin.
  norm_list; auto.
Qed.

Theorem exchange_seqn_l13 :
  forall (n:nat),
    (forall (f:frame) (g l1 l2:context) (A B C:formula),
      seqn n f g (l1++A::B::l2) C ->
      seqn n f g (l1++B::A::l2) C) /\
    (forall (f:frame) (p1 p2 g l:context) (A B C:formula),
      seqn n ((p1++A::B::p2)::f) g l C ->
      seqn n ((p1++B::A::p2)::f) g l C).
Proof.
  eapply complete_nat_ind.
  split; intros.

  inversion H; subst; auto;
  try solve [contradict_plus_eq_O];
  repeat list_eq_mismatch_analysis; norm_list;
  tryall_seqn_constr auto auto.

  inversion H; subst; auto;
  try solve [contradict_plus_eq_O];
  repeat list_eq_mismatch_analysis; norm_list;
  tryall_seqn_constr auto auto.
  
  intros.
  assert (forall (m : nat) (f : frame) (g l1 l2 : context)
    (A B C : formula),
    m < n -> seqn m f g (l1 ++ A :: B :: l2) C -> 
    seqn m f g (l1 ++ B :: A :: l2) C) as IH1.
  intros; eapply H;
  [lia|auto].
  
  assert (forall (m:nat) (f : frame) (p1 p2 g l : context)
    (A B C : formula),
       m<n -> seqn m ((p1 ++ A :: B :: p2) :: f) g l C ->
       seqn m ((p1 ++ B :: A :: p2) :: f) g l C) as IH2.
  intros; eapply H;
  [lia|auto].
  clear H.

  split; intros.
  
  inversion H; subst;
  tryall_seqn_constr auto auto;

  repeat list_eq_mismatch_analysis;
  norm_list;
  tryall_seqn_constr auto auto;

  let tac1 :=
    eapply IH1; [lia|norm_list; auto]
  in
  let tac :=
    norm_list; auto;
    try solve [
      match goal with
        | |- seqn _ _ _ ?ll _ => 
          rewrite_list ll [1,0,0,1] tac1
      end] 
  in
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqn_constr tac tac.

  Case "conj_l1".
    try_seqn; norm_list.
    eapply IH1; [lia|].
    rewrite head_cons; rewrite app_assoc.
    eapply IH1; [lia|norm_list; auto].
  
  Case "conj_l1".
    try_seqn; norm_list.
    eapply IH1; [lia|].
    rewrite head_cons; rewrite app_assoc.
    eapply IH1; [lia|norm_list; auto].

  Case "conj_l1".
    try_seqn; norm_list.
    rewrite head_cons; rewrite app_assoc.
    eapply IH1; [lia|].
    norm_list;
    eapply IH1; [lia|auto].

  Case "imp_l2".
    try_seqn_b; norm_list.
    eapply exchange_seqn_p_to_mid.
    eapply IH2; [lia|].
    eapply exchange_seqn_p_to_begin.
    auto.
    eapply IH1; [lia|auto].

  Case "imp_l3".
    try_seqn; norm_list.
    eapply exchange_seqn_p_to_mid.
    eapply IH2; [lia|].
    eapply exchange_seqn_p_to_begin.
    auto.
    eapply IH1; [lia|auto].

  (* Rocq 9: use the second induction hypothesis for the box_r goal left by auto. *)
  Case "box_r".
    eapply seqn_box_r.
    eapply IH2; [lia|auto].

  Case "dia_rb".
    try_seqn_b; norm_list.
    eapply exchange_seqn_p_to_mid.
    eapply IH2; [lia|].
    eapply exchange_seqn_p_to_begin.
    auto.

  
  inversion H; subst;
  tryall_seqn_constr auto auto;

  repeat list_eq_mismatch_analysis;
  norm_list;
  tryall_seqn_constr auto auto;

  let tac1 :=
    eapply IH2; [lia|norm_list; auto]
  in
  let tac2 :=
    eapply IH1; [lia|norm_list; auto]
  in
  let tac3 :=
    eapply IH2; [lia|norm_list; eapply exchange_seqn_p_pred; auto]
  in
  let tac :=
    norm_list; auto;
    try solve [
      match goal with
        | |- seqn _ (?pp::_) _ _ _ => 
          rewrite_list pp [1,0,0,1] tac1
      end];
    try solve [
      eapply exchange_seqn_p_pred;
      match goal with
        | |- seqn _ (?pp::_) _ _ _ => 
          rewrite_list pp [1,0,0,1] tac3
      end];
    try solve [
      match goal with
        | |- seqn _ _ _ ?ll _ => 
          rewrite_list ll [1,0,0,1] tac2
      end] 
  in
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqn_constr tac tac.

  Case "conj_l3".
  try_seqn; norm_list.
  eapply IH2; [lia|].
  rewrite head_cons with (a:=A0); rewrite app_assoc.
  eapply IH2; [lia|norm_list; auto].

  Case "conj_l3".
  try_seqn; norm_list.
  rewrite head_cons with (a:=A0); rewrite app_assoc.
  eapply IH2; [lia|norm_list].
  eapply IH2; [lia|norm_list; auto].
  
  Case "conj_l3".
  try_seqn; norm_list.
  eapply IH2; [lia|].
  rewrite head_cons with (a:=A0); rewrite app_assoc.
  eapply IH2; [lia|norm_list; auto].
Qed.

Theorem exchange_seqn_l1_mid :
  forall (l2:context) (n:nat) (f:frame) (g l1 l3:context) (A C:formula),
    (seqn n f g (l1++A::l2++l3) C -> seqn n f g (l1++l2++A::l3) C) /\
    (seqn n f g (l1++l2++A::l3) C -> seqn n f g (l1++A::l2++l3) C).
Proof.
  induction l2.
  simpl; auto.
  simpl; intros; split; intros.
  rewrite head_cons; rewrite app_assoc.
  eapply IHl2; norm_list.
  eapply exchange_seqn_l13; auto.

  eapply exchange_seqn_l13; auto.
  rewrite head_cons; rewrite app_assoc.
  eapply IHl2; norm_list; auto.
Qed.

Theorem exchange_seqn_l1_pred :
  forall (n:nat) (f:frame) (g l:context) (A B C:formula),
    seqn n f g (A::B::l) C -> seqn n f g (B::A::l) C.
Proof.
  intros.
  replace (B::A::l) with ([]++B::A::l).
  eapply exchange_seqn_l13.
  norm_list; auto.
  simpl; auto.
Qed.

Theorem exchange_seqn_l2 :
  forall (n:nat),
    (forall (f:frame) (g1 g2 l:context) (A B C:formula),
      seqn n f (g1++A::B::g2) l C ->
      seqn n f (g1++B::A::g2) l C) /\
    True.
Proof.
  eapply complete_nat_ind.
  split; intros; auto.

  inversion H; subst; auto;
  try solve [contradict_plus_eq_O];
  repeat list_eq_mismatch_analysis; norm_list;
  tryall_seqn_constr auto auto.

  intros; split; auto; intros.
  
  inversion H0; subst;
  
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqn_constr auto auto;

  let tac1 :=
    eapply H; [lia|norm_list; auto]
  in
  let tac :=
    norm_list; auto;
    match goal with
    | |- seqn _ _ ?gg _ _ => 
      rewrite_list gg [1,0,0,1] tac1
    end
  in
  repeat list_eq_mismatch_analysis;
  norm_list; tryall_seqn_constr tac tac.
  
  Case "conj_l2".
  try_seqn; norm_list.
  eapply H; [lia|norm_list; auto].
  rewrite head_cons; rewrite app_assoc.
  eapply H; [lia|norm_list; auto].

  Case "conj_l2".
  try_seqn; norm_list.
  eapply H; [lia|norm_list; auto].
  rewrite head_cons; rewrite app_assoc.
  eapply H; [lia|norm_list; auto].
  
  Case "conj_l2".
  try_seqn; norm_list.
  rewrite head_cons; rewrite app_assoc.
  eapply H; [lia|norm_list; auto].
  eapply H; [lia|norm_list; auto].
Qed.

Theorem exchange_seqn_l3_pred_pred :
  forall (n:nat) (f:frame) (p g l:context) (A B C:formula),
    seqn n ((A::B::p)::f) g l C -> seqn n ((B::A::p)::f) g l C.
Proof.
  intros.
  replace ((B::A::p)::f) with ([]++(B::A::p)::f).
  replace (B::A::p) with ([]++B::A::p).
  eapply exchange_seqn_l13.
  norm_list; auto.
  norm_list; auto.
  norm_list; auto.
Qed.

Theorem exchange_seqn_l2_pred:
  forall (n:nat) (f:frame) (g l:context) (A B C:formula),
    seqn n f (A::B::g) l C -> seqn n f (B::A::g) l C.
Proof.
  intros.
  replace (B::A::g) with ([]++B::A::g).
  eapply exchange_seqn_l2.
  norm_list; auto.
  norm_list; auto.
Qed.

Theorem exchange_seqn_l1_to_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqn n f g (A::l1++l2) C -> seqn n f g (l1++A::l2) C.
Proof.
  intros.
  replace (l1++A::l2) with ([]++l1++A::l2).
  eapply exchange_seqn_l1_mid.
  norm_list; auto.
  norm_list; auto.
Qed.

Theorem exchange_seqn_l2_mid:
  forall (g2:context) (n:nat) (f:frame) (l g1 g3:context) (A C:formula),
    (seqn n f (g1++A::g2++g3) l C -> seqn n f (g1++g2++A::g3) l C) /\
    (seqn n f (g1++g2++A::g3) l C -> seqn n f (g1++A::g2++g3) l C).
Proof.
  induction g2.
  simpl; auto.

  simpl; intros; split; intros.
  rewrite head_cons; rewrite app_assoc.
  eapply IHg2; norm_list;
  eapply exchange_seqn_l2; auto.
  
  eapply exchange_seqn_l2.
  rewrite head_cons; rewrite app_assoc.
  eapply IHg2; norm_list; auto.
Qed.

Theorem exchange_seqn_l2_to_mid:
  forall (n:nat) (f:frame) (g1 g2 l:context) (A C:formula),
    seqn n f (A::g1++g2) l C -> seqn n f (g1++A::g2) l C.
Proof.
  intros.
  replace (g1++A::g2) with ([]++g1++A::g2).
  eapply exchange_seqn_l2_mid.
  norm_list; auto.
  norm_list; auto.
Qed.


Theorem exchange_seqn_l3_mid:
  forall (p2:context) (n:nat) (f:frame) (p1 p3 g l:context) (A C:formula),
    (seqn n ((p1++A::p2++p3)::f) g l C ->
      seqn n ((p1++p2++A::p3)::f) g l C) /\
    (seqn n ((p1++p2++A::p3)::f) g l C ->
      seqn n ((p1++A::p2++p3)::f) g l C).
Proof.
  induction p2.
  simpl; auto.
  simpl; intros; split; intros.
  rewrite @head_cons with (a:=a); rewrite app_assoc.
  eapply IHp2; norm_list;
  eapply exchange_seqn_l13; auto.
  
  eapply exchange_seqn_l13.
  rewrite @head_cons with (a:=a); rewrite app_assoc.
  eapply IHp2; norm_list; auto.
Qed.

Theorem exchange_seqn_l3_to_mid:
  forall (n:nat) (f:frame) (p1 p2 g l:context) (A C:formula),
    seqn n ((A::p1++p2)::f) g l C ->
    seqn n ((p1++A::p2)::f) g l C.
Proof.
  intros.
  replace (p1++A::p2) with ([]++p1++A::p2).
  eapply exchange_seqn_l3_mid.
  norm_list; auto.
  norm_list; auto.
Qed.

Theorem exchange_seqn_l1_to_begin:
  forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqn n f g (l1++A::l2) C -> seqn n f g (A::l1++l2) C.
Proof.
  intros.
  replace (A::l1++l2) with ([]++A::l1++l2).
  eapply exchange_seqn_l1_mid.
  norm_list; auto.
  norm_list; auto.
Qed.

Hint Resolve exchange_seqn_l1_to_begin.
Hint Resolve seqle_seqn.
Hint Resolve seqn_seqle.

Theorem exchange_seqle_l1_to_begin:
  forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqle n f g (l1++A::l2) C ->
    seqle n f g (A::l1++l2) C.
Proof.
  intros.
  eapply seqle_seqn in H.
  destruct H as [m [Hmle Hm]].
  eauto.
Qed.

Hint Resolve exchange_seqle_l1_to_begin.
Hint Resolve exchange_seqn_l1_pred.

Theorem exchange_seqle_l1_pred :
  forall (n : nat) (f : frame) (g l : context) (A B C : formula),
    seqle n f g (A :: B :: l) C -> seqle n f g (B :: A :: l) C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs;
  eauto with arith.
Qed.

Theorem exchange_seqn_l1_pred2 :
  forall (n : nat) (f : frame) (g l : context) (A B1 B2 C : formula),
    seqn n f g (A :: B1 :: B2 :: l) C -> 
    seqn n f g (B1 :: B2 :: A :: l) C.
Proof.
  intros.
  replace (B1::B2::A::l) with ([B1,B2]++A::l); [|norm_list; auto].
  eapply exchange_seqn_l1_to_mid.
  norm_list; auto.
Qed.

Hint Resolve exchange_seqn_l1_pred2.

Theorem exchange_seqle_l1_pred2 :
  forall (n : nat) (f : frame) (g l : context) (A B1 B2 C : formula),
    seqle n f g (A :: B1 :: B2 :: l) C -> 
    seqle n f g (B1 :: B2 :: A :: l) C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs;
  eauto with arith.
Qed.

Hint Resolve exchange_seqle_l1_pred2.
Hint Resolve exchange_seqn_p_to_mid.
Hint Resolve exchange_seqn_p_to_begin.

Theorem exchange_seqle_p_to_mid :
  forall (f1 f2 : frame) (n : nat) (p g l : context) (C : formula),
    seqle n (p :: f1 ++ f2) g l C -> seqle n (f1 ++ p :: f2) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs;
  eauto with arith.
Qed.

Theorem exchange_seqle_p_to_begin :
  forall (f1 f2 : frame) (n : nat) (p g l : context) (C : formula),
    seqle n (f1 ++ p :: f2) g l C -> seqle n (p :: f1 ++ f2) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs;
  eauto with arith.
Qed.

Hint Resolve exchange_seqle_p_to_mid.
Hint Resolve exchange_seqle_p_to_begin.

Hint Resolve exchange_seqn_l3_pred_pred.

Theorem exchange_seqle_l3_pred_pred :
  forall (n : nat) (f : frame) (p g l : context) (A B C : formula),
    seqle n ((A :: B :: p) :: f) g l C -> 
    seqle n ((B :: A :: p) :: f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs;
  eauto with arith.
Qed.

Theorem exchange_seqle_l3_pred_pred2:
  forall (n : nat) (f : frame) (p g l : context) (A B1 B2 C : formula),
    seqle n ((A::B1::B2::p)::f) g l C -> 
    seqle n ((B1::B2::A::p)::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  replace (B1::B2::p) with ([B1, B2]++p) in H1;
  [|norm_list; auto].
  eapply exchange_seqn_l3_to_mid in H1.
  eauto with arith.
Qed.

Hint Resolve exchange_seqle_l3_pred_pred.
Hint Resolve exchange_seqle_l3_pred_pred2.

Hint Resolve exchange_seqn_p_pred.
Theorem exchange_seqle_p_pred :
  forall (f : frame) (n : nat) (p1 p2 g l : context) (C : formula),
    seqle n (p1 :: p2 :: f) g l C -> seqle n (p2 :: p1 :: f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs;
  eauto with arith.
Qed.

Hint Resolve exchange_seqn_l2_pred.

Theorem exchange_seqle_l2_pred :
  forall (n : nat) (f : frame) (g l : context) (A B C : formula),
    seqle n f (A :: B :: g) l C -> seqle n f (B :: A :: g) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs;
  eauto with arith.
Qed.

Theorem exchange_seqle_l2_pred2 :
  forall (n : nat) (f : frame) (g l : context) (A B1 B2 C : formula),
    seqle n f (A :: B1 :: B2 :: g) l C -> 
    seqle n f (B1 :: B2 :: A :: g) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  replace (B1::B2::g) with ([B1, B2]++g) in H1;
  [|norm_list; auto].
  eapply exchange_seqn_l2_to_mid in H1.
  eauto with arith.
Qed.

Hint Resolve exchange_seqle_l2_pred.
Hint Resolve exchange_seqle_l2_pred2.

Hint Resolve exchange_seqn_p_mid.

Theorem exchange_seqle_p_mid :
  forall (f2 f1 f3 : frame) (n : nat) (p g l : context) (C : formula),
    (seqle n (f1 ++ p :: f2 ++ f3) g l C ->
    seqle n (f1 ++ f2 ++ p :: f3) g l C) /\
    (seqle n (f1 ++ f2 ++ p :: f3) g l C ->
    seqle n (f1 ++ p :: f2 ++ f3) g l C).
Proof.
  intros; split; intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply exchange_seqn_p_mid in H1; eauto with arith.
  eapply seqle_seqn in H; destruct_conjs.
  eapply exchange_seqn_p_mid in H1; eauto with arith.
Qed.

Hint Resolve exchange_seqle_p_mid.

Theorem exchange_seqle_p_pred2: 
  forall (f : frame) (n : nat) (p p1 p2 g l : context) (C : formula),
    seqle n (p :: p1 :: p2 :: f) g l C -> 
    seqle n (p1 :: p2 :: p :: f) g l C.
Proof.
  intros.
  replace (p1::p2::p::f) with ([]++[p1,p2]++p::f); [|norm_list; auto].
  eapply exchange_seqle_p_mid with (f3:=f).
  norm_list; auto.
Qed.

Hint Resolve exchange_seqle_p_pred2.


Theorem exchange_seqle_l3_pred_to_mid:
  forall (n:nat) (f:frame) (p1 p2 g l:context) (A C:formula),
    seqle n ((A::p1++p2)::f) g l C ->
    seqle n ((p1++A::p2)::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H.
  destruct_conjs.
  replace ((A::p1++p2)::f) with ([]++([]++A::p1++p2)::f) in H1.
  eapply exchange_seqn_l3_mid in H1.
  norm_list_all.
  eauto.
  norm_list; auto.
Qed.

Theorem exchange_seqle_l3_pred_to_begin:
  forall (n:nat) (f:frame) (p1 p2 g l:context) (A C:formula),
    seqle n ((p1++A::p2)::f) g l C ->
    seqle n ((A::p1++p2)::f) g l C.
Proof.
  intros.
  eapply seqle_seqn in H.
  destruct_conjs.
  replace ((p1++A::p2)::f) with ([]++([]++p1++A::p2)::f) in H1.
  eapply exchange_seqn_l3_mid in H1.
  norm_list_all.
  eauto.
  norm_list; auto.
Qed.

Theorem exchange_seqle_l1_to_mid:
  forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqle n f g (A::l1++l2) C ->
    seqle n f g (l1++A::l2) C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  eapply exchange_seqn_l1_to_mid in H1.
  eauto.
Qed.

Theorem exchange_seqle_l2_to_begin :
  forall (n:nat) (f:frame) (g1 g2 l:context) (A C:formula),
    seqle n f (g1++A::g2) l C -> seqle n f (A::g1++g2) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  replace (g1++A::g2) with ([]++g1++A::g2) in H1.
  eapply exchange_seqn_l2_mid in H1.
  norm_list_all; eauto.
  norm_list; auto.
Qed.

Theorem exchange_seqle_l2_to_mid :
  forall (n:nat) (f:frame) (g1 g2 l:context) (A C:formula),
    seqle n f (A::g1++g2) l C -> seqle n f (g1++A::g2) l C.
Proof.
  intros.
  eapply seqle_seqn in H; destruct_conjs.
  replace (A::g1++g2) with ([]++A::g1++g2) in H1.
  eapply exchange_seqn_l2_mid in H1.
  norm_list_all; eauto.
  norm_list; auto.
Qed.

Theorem exchange_seq_p_to_mid:
  forall (f1 f2:frame) (p g l:context) (C:formula),
    seq (p::f1++f2) g l C -> seq (f1++p::f2) g l C.
Proof.
  intros.
  eapply seq_seqn in H.
  destruct_conjs; eauto.
Qed.

Theorem exchange_seq_p_pred :
  forall (f:frame) (p1 p2 g l:context) (C:formula),
    seq (p1::p2::f) g l C -> seq (p2::p1::f) g l C.
Proof.
  intros.
  eapply seq_seqn in H.
  destruct_conjs; eauto.
Qed.
