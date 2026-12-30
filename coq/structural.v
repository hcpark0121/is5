Require Import contraction.
Require Export contraction_global.

(** structural.v
   - Author : Hyungchul Park

   The theorem structural and ltac apply_structural is the core of this file.
   We have seen a several size-preserving structural properties of this system.
   It is quite common to apply various structural properties to prove a goal.
   The apply_structural ltac automatically applies structural properties to prove the current goal. 
*)

(*
   Some properties on incl. We will use properties on incl to prove the
   structural theorem.
  *)
Theorem incl_split {X:Type} :
  forall (l1 l2 ll:list X),
    incl (l1++l2) ll -> incl l1 ll /\ incl l2 ll.
Proof.
  induction l1.
  simpl; intros; split; auto.
  unfold incl; intros.
  inversion H0.

  simpl; intros; split; intros.
  eapply incl_tran with (m:=a::l1++l2); auto.
  unfold incl; intros.
  eapply in_inv in H0.
  destruct H0.
  subst; eapply in_eq.
  eapply in_cons.
  eapply in_or_app; auto.
  
  eapply incl_tran with (m:=a::l1++l2); auto.
  unfold incl; intros.
  eapply in_cons.
  eapply in_or_app; auto.
Qed.

Theorem incl_in {X:Type} :
  forall (a:X) (l1 l2 ll:list X),
    incl (l1++a::l2) ll ->
    exists l11, exists l22,
      ll = l11++a::l22 /\ incl (l1++a::l2) (l11++a::l22).
Proof.
  intros.
  assert (In a ll).
  eapply incl_split in H.
  destruct H.
  unfold incl in H0.
  pose proof (H0 a).
  eapply H1.
  eapply in_eq.
  eapply in_split in H0.
  destruct H0 as [l11 [l22 H0]].
  exists l11; exists l22; split; subst; auto.
Qed.

Theorem incl_inv {X:Type} :
  forall (a:X) (l1 l2:list X),
    incl (a::l1) l2 ->
    In a l2 /\ incl l1 l2.
Proof.
  unfold incl.
  intros.
  split.
  eapply H; eapply in_eq.
  intros.
  eapply H.
  eapply in_cons; auto.
Qed.

Hint Resolve @incl_in @incl_split @incl_in : v62.
(* Rocq 9: restore list membership hints from the old v62 database. *)
#[export] Hint Resolve in_eq in_cons in_inv in_nil in_app_or in_or_app : v62.

(** Intermediate theorem to prove structural theorem.
   If we have proof of seqle n f g l C, then we may get proof of
   seqle n f g' l C where incl g' g. Therefore this theorem covers
   contraction, exchange, weakening of formulas in l2.
*)
Theorem incl_seqle_l2_aux:
  forall (n:nat) (f:frame) (g1 g2 g l:context) (C:formula),
    seqle n f (g++g1) l C ->
    incl g1 g2 ->
    seqle n f (g++g2) l C.
Proof.
  induction g1.
  intros.
  rewrite app_nil_r in H.
  eapply weakening_seqle_l2_app_r; auto.

  intros.
  assert (In a g2).
  unfold incl in H0; apply H0.
  eauto.
  eapply in_split in H1; destruct_conjs; subst.
  rewrite app_assoc; eapply exchange_seqle_l2_to_mid.
  eapply contraction_l2.
  rewrite app_comm_cons; eapply exchange_seqle_l2_to_begin.
  norm_list; eapply exchange_seqle_l2_to_begin.
  rewrite head_cons in H; rewrite app_assoc in H.
  rewrite head_cons; rewrite app_assoc.
  eapply IHg1; eauto with v62.
  (* Rocq 9: remove the head from incl explicitly rather than relying on auto hints. *)
  unfold incl in *; intros x Hx; apply H0; right; exact Hx.
Qed.

Theorem incl_seqle_l2:
  forall (n:nat) (f:frame) (g1 g2 l:context) (C:formula),
    seqle n f g1 l C ->
    incl g1 g2 ->
    seqle n f g2 l C.
Proof.
  intros.
  eapply incl_seqle_l2_aux with (g:=nil) (g1:=g1).
  simpl; auto.
  auto.
Qed.

(** inclusion property of l1 context
*)
Theorem incl_seqle_l1_aux:
  forall (l1:context) (n:nat) (f:frame) (g l l2:context) (C:formula),
    seqle n f g (l++l1) C ->
    (forall (A:formula), In A l1 -> (In A g) \/ (In A l2)) ->
    seqle n f g (l++l2) C.
Proof.
  induction l1.
  simpl; intros.
  rewrite app_nil_r in H.
  eapply weakening_seqle_l1_app_r; auto.

  intros.
  destruct (H0 a).
  left; auto.
  
  eapply in_split in H1.
  destruct H1 as [g1 [g2 H1]];
  subst.
  
  eapply exchange_seqle_l2_to_mid.
  eapply contraction_gl.
  eapply exchange_seqle_l2_to_begin.
  eapply exchange_seqle_l1_to_begin.
  replace (l++a::l2) with ((l++[a])++l2).
  eapply IHl1.
  norm_list; auto.
  intros.
  eapply H0.
  eauto with v62.
  norm_list; auto.

  eapply in_split in H1.
  destruct H1 as [ll1 [ll2 H1]]; subst.

  rewrite app_assoc.
  eapply exchange_seqle_l1_to_mid.
  eapply contraction_l1.
  norm_list; rewrite app_comm_cons.
  eapply exchange_seqle_l1_to_begin.
  norm_list.
  replace (a::l++a::ll1++ll2) with (a::(l++a::ll1)++ll2).
  eapply exchange_seqle_l1_to_begin.
  norm_list.
  replace (l++a::ll1++a::ll2) with ((l++[a])++ll1++a::ll2).
  eapply IHl1.
  norm_list; auto.
  intros.
  eapply H0.
  eauto with v62.

  norm_list; auto.
  norm_list; auto.
Qed.

Theorem incl_seqle_l1:
  forall (n:nat) (f:frame) (g l1 l2:context) (C:formula),
    seqle n f g l1 C ->
    incl l1 (g++l2) -> 
    seqle n f g l2 C.
Proof.
  intros.
  replace l2 with ([]++l2).
  eapply incl_seqle_l1_aux with (l1:=l1).
  norm_list; auto.
  unfold incl in H0.
  intros.
  pose proof (H0 A H1).
  eauto with v62.
  norm_list; auto.
Qed.

(** inclusion property on a context in frame
*)
Theorem incl_seqle_l33_aux:
  forall (p1:context) (n:nat) (f:frame) (p p2 g l:context) (C:formula),
    seqle n ((p++p1)::f) g l C ->
    (forall A:formula, In A p1 -> In A p2 \/ In A g) ->
    seqle n ((p++p2)::f) g l C.
Proof.
  induction p1.

  simpl; intros; auto.
  eapply weakening_seqle_l3_app_r.
  replace (p++[]) with p in H; auto.
  rewrite app_nil_r; auto.

  simpl; intros.
  destruct (H0 a).
  left; auto.
  
  eapply in_split in H1.
  destruct H1 as [pp1 [pp2 H1]]; subst.
  
  rewrite app_assoc.
  eapply exchange_seqle_l3_pred_to_mid.
  eapply contraction_l3.
  rewrite app_comm_cons.
  eapply exchange_seqle_l3_pred_to_begin.
  norm_list.
  eapply exchange_seqle_l3_pred_to_begin.
  replace (p++a::pp1++a::pp2) with ((p++[a])++(pp1++a::pp2)).
  eapply IHp1.
  norm_list; auto.
  intros.
  eapply H0.
  eauto.
  norm_list; auto.

  eapply in_split in H1.
  destruct H1 as [gg1 [gg2 H1]]; subst.
  
  eapply exchange_seqle_l2_to_mid.
  eapply contraction_pg.
  eapply exchange_seqle_l2_to_begin.
  eapply exchange_seqle_l3_pred_to_begin.
  replace (p++a::p2) with ((p++[a])++p2).
  eapply IHp1.
  norm_list; auto.
  intros; eapply H0.
  eauto.
  norm_list; auto.
Qed.

Theorem incl_seqle_l33:
  forall (n:nat) (f:frame) (p1 p2 g l:context) (C:formula),
    seqle n (p1::f) g l C ->
    incl p1 (g++p2) ->
    seqle n (p2::f) g l C.
Proof.
  intros.
  replace p2 with ([]++p2).
  eapply incl_seqle_l33_aux with (p1:=p1).
  norm_list; auto.
  unfold incl in H0; intros.
  pose proof (H0 A H1).
  eapply in_app_or in H2.
  destruct H2; auto.
  norm_list; auto.
Qed.

(** inclusion property on l3 context which is included in the l1 context 
   of conclusion seqle
*)
Theorem incl_seqle_l31_aux:
  forall (l1:context) (n:nat) (f:frame) (g l l2:context) (C:formula),
    seqle n ((l++l1)::f) g (l++l2) C ->
    (forall A, In A l1 -> In A l2 \/ In A g) ->
    seqle n f g (l++l2) C.
Proof.
  induction l1.
  simpl; intros; auto.
  replace (l++[]) with l in H.
  eapply weakening_seqle_l3_app_r with (pp:=l2) in H.
  eapply contraction_pl in H.
  auto.
  auto.
  rewrite app_nil_r; auto.

  simpl; intros.
  destruct (H0 a); auto.
  eapply in_split in H1.
  destruct H1 as [ll1 [ll2 H1]]; subst.
  rewrite app_assoc.
  eapply exchange_seqle_l1_to_mid.
  eapply contraction_l1.
  rewrite app_comm_cons.
  eapply exchange_seqle_l1_to_begin.
  norm_list.
  eapply exchange_seqle_l1_to_begin.
  rewrite head_cons; rewrite app_assoc.
  eapply IHl1; norm_list.
  eapply exchange_seqle_l1_to_mid.
  eapply weakening_seqle_l1.
  auto.
  intros.
  eapply H0.
  eauto with v62.
  
  eapply in_split in H1.
  destruct H1 as [ll1 [ll2 H1]]; subst.
  eapply exchange_seqle_l2_to_mid.
  eapply contraction_gl.
  eapply exchange_seqle_l2_to_begin.
  eapply exchange_seqle_l1_to_begin.
  replace (l++a::l2) with ((l++[a])++l2).
  eapply IHl1 with (l:=l++[a]).
  norm_list.
  eapply exchange_seqle_l1_to_mid.
  eapply weakening_seqle_l1.
  auto.
  intros; eapply H0.
  eauto with v62.
  norm_list; auto.
Qed.

Theorem incl_seqle_l31:
  forall (n:nat) (f:frame) (g l1 l2:context) (C:formula),
    seqle n (l1::f) g l2 C ->
    incl l1 (g++l2) ->
    seqle n f g l2 C.
Proof.
  intros.
  rewrite <- app_nil_l with (l:=l2).
  eapply incl_seqle_l31_aux.
  norm_list; apply H.
  unfold incl in H0.
  intros.
  pose proof (H0 A H1).
  eapply in_app_or in H2.
  destruct H2; eauto.
Qed.

(** inclusion property on a context in frame
   The context is included either in a contex of frame or in a local context.
*)
Theorem incl_seqle_p_aux:
  forall (f1:frame) (n:nat) (f f2:frame) (g l:context) (C:formula),
    seqle n (f++f1) g l C ->
    (forall p, In p f1 -> 
      (exists p', In p' f2 /\ incl p (g++p')) \/
      incl p (g++l)) ->
    seqle n (f++f2) g l C.
Proof.
  induction f1.
  simpl; intros.
  rewrite app_nil_r in H.
  eapply weakening_seqle_p_app_r.
  auto.

  intros.
  destruct (H0 a).
  auto.
  destruct H1 as [p' [H1 H2]].
  eapply in_split in H1.
  destruct H1 as [ll1 [ll2 H1]]; subst.
  rewrite app_assoc.
  eapply exchange_seqle_p_to_mid;
  eapply contraction_pp.
  rewrite app_comm_cons;
  eapply exchange_seqle_p_to_begin.
  norm_list; eapply exchange_seqle_p_to_begin.
  rewrite head_cons; rewrite app_assoc.
  eapply IHf1.
  norm_list.
  eapply exchange_seqle_p_to_mid.
  eapply incl_seqle_l33 with (p1:=a).
  eauto.
  auto.
  intros.
  apply H0; auto.
  eauto with v62.

  eapply incl_seqle_l31 with (l1:=a); auto.
  eapply exchange_seqle_p_to_begin.
  rewrite head_cons; rewrite app_assoc.
  eapply IHf1.
  norm_list; auto.
  intros.
  eapply H0.
  eauto with v62.
Qed.

Theorem incl_seqle_p:
  forall (n:nat) (f1 f2:frame) (g l:context) (C:formula),
    seqle n f1 g l C ->
    (forall p, In p f1 -> 
      (exists p', In p' f2 /\ incl p (g++p')) \/
      incl p (g++l)) ->
    seqle n f2 g l C.
Proof.
  intros.
  replace f2 with ([]++f2).
  eapply incl_seqle_p_aux.
  norm_list; apply H.
  intros.
  apply H0.
  auto.
  norm_list; auto.
Qed.

(** This theorem integrates all the structural properties of seqle.
*)
Theorem structural:
  forall (n:nat) (f f':frame) (g l g' l':context) (C:formula),
    seqle n f g l C ->
    incl g g' ->
    incl l (g'++l') ->
    (forall p, In p f -> 
      (exists p', In p' f' /\ incl p (g'++p')) \/ 
      incl p (g'++l')) ->
    seqle n f' g' l' C.
Proof.
  intros.
  eapply incl_seqle_l2 in H; [|apply H0].
  eapply incl_seqle_l1 in H; [|apply H1].
  eapply incl_seqle_p with (f1:=f).
  auto.
  intros.
  destruct (H2 p H3); destruct_conjs; auto.
Qed.

(** The following ltacs are for the automation of application of structural theorem *)

Ltac repeat_in_test :=
  repeat match goal with
  | H:In ?a ?l1 |- In ?a (?l1++?l2) => eapply in_or_app; left; auto
  | |- In ?a (?l1++?l2) => eapply in_or_app; right
  | |- In ?a (?a::?l) => eapply in_eq
  | |- In ?a (?b::?l) => eapply in_cons
  | |- In ?a ?l => auto
  end.

Ltac repeat_incl_test :=
  repeat match goal with
  | |- incl [?a] ?l1 => unfold incl; intros a_incl a_in;
                        inversion a_in; subst;
                        [repeat_in_test|
                         match goal with H:False|-_ => inversion H end]
  | |- incl (?l1++?l2) ?l3 => eapply incl_app
  | |- incl (?a::?l1) ?l2 => eapply incl_cons; repeat_in_test
  | |- incl [] ?l => unfold incl; 
    intros a_incl_nil H_incl_nil; inversion H_incl_nil
  | |- incl ?l1 ?l2 => unfold incl; intros; repeat_in_test
  end.

Ltac repeat_incl_p_test1 :=
  let tac :=
    idtac; match goal with
    | |- exists pp', In pp' (?ff1++?pp1::?ff2) /\ incl ?pp ?ggpp' =>
      exists pp1; norm_list;
      split; [repeat_in_test|repeat_incl_test]
    end
  in
  left;
  change (context) with (list formula) in *;
  change (frame) with (list (list formula)) in *;
  match goal with
  | |- exists pp', In pp' ?ff /\ incl ?pp ?ggpp' =>
    try solve [
      rewrite_list ff [1,0,1] tac]
  end.

Ltac repeat_incl_p_test2 :=
  right; repeat_incl_test; eauto with v62.

Ltac repeat_incl_p_test :=
  repeat match goal with
  | H: In ?p (?l1++?l2) |- _ => eapply in_app_or in H;
    destruct H; [repeat_in_test|]
  | H: In ?p (?a::?l) |- _ => eapply in_inv in H;
    destruct H; [subst; repeat_in_test|]
  | H: In ?p ?l |- _ => 
    left; exists p; split; [repeat_in_test|repeat_incl_test]
  | |- _ => solve [repeat_incl_p_test1|repeat_incl_p_test2]
  end.

(** apply_strucutural solves the goal by applying the theorem structural with
   ltacs. the ltacs solve the subgoals resulting from the theorem.
*)
Ltac apply_structural H :=
  norm_list_all;
  move_to_bottom H;
  match goal with
  | H:seqle ?nn ?ff ?gg ?ll ?CC |- _ =>
    eapply structural with (f:=ff) (g:=gg) (l:=ll); norm_list;
    [apply H|
     repeat_incl_test|
     repeat_incl_test|
     intros; repeat_incl_p_test]
  end.


(** testing lemmas for apply_structural.
   These lemmas serve as examples of using apply_structural
*)
Lemma structural_test3 : forall (n:nat) (f2:frame) (p g1 g2 l:context) (A B C:formula),
  seqle n ((f_top :: B :: p) :: f2) (g1 ++ f_imp A B :: g2) l C -> 
  seqle n ((B :: f_top :: p) :: f2) (g1 ++ f_imp A B :: g2) l C.
Proof.
  intros.
  apply_structural H.
Qed.

Lemma structural_test1 : forall (n:nat) (f:frame) (g l1 l2:context) (A B C:formula),
  seqle n f g (A::l1++B::l2) C -> seqle n f g ([B,A]++l1++l2) C.
Proof.
  intros.
  apply_structural H.
Qed.

Lemma structural_test2 : forall (n:nat) (f2:frame) (p g1 g0:context) (B0 A0 A B:formula),
seqle n ((B0 :: p) :: f2) (g1 ++ f_imp A0 B0 :: g0) [] (f_disj A B) ->
seqle n f2 (g1 ++ f_imp A0 B0 :: g0) (B0 :: p) (f_disj A B).
Proof.
  intros.
  apply_structural H.
Qed.

Lemma structural_test4 : forall (n:nat) (f2:frame) (g1 g0 p:context) (A A0 B0 C:formula),
  seqle n f2 (g1 ++ f_imp A0 B0 :: g0) (A :: p) C ->
  seqle n f2 (g1 ++ f_imp A0 B0 :: g0) (A :: B0 :: p) C.
Proof.
  intros.
  apply_structural H.
Qed.

Lemma structural_test5 : forall (n:nat) (f1 f2:frame) (p1 p2 p g l:context) (A C:formula),
  seqle n ([A] :: (f_top :: p) :: f1 ++ (p1 ++ p2) :: f2) g l C ->
  seqle n ((f_top :: p) :: [A] :: f1 ++ (p1 ++ p2) :: f2) g l C.
Proof.
  intros.
  apply_structural H.
Qed.

Lemma structural_test6 : forall (n0 n:nat) (f1 f2:frame) (p1 p2 l g:context) (A B:formula),
  seqle n0 (l :: f1 ++ (p1 ++ f_imp A B :: p2) :: f2) g [] (f_p n) ->
  seqle n0 ((p1 ++ f_imp A B :: p2) :: f1 ++ l :: f2) g [] (f_p n).
Proof.
  intros.
  apply_structural H.
Qed.
