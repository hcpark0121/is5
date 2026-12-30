(** Basic.v 
- Author : Hyungchul Park

This file contains common Ltacs and Lemmas.

Case_aux and Case tatics are from Software Foundations by Benjamin C. Pierce.
*)

From Stdlib Require String. Export String.StringSyntax. Open Scope string_scope.
Require Export Stdlib.Program.Tactics.
Require Export Lia.


(** printing current goal. It is for debugging. *)
Ltac print_goal :=
  match goal with
  | |- ?g => idtac g
  end.

(** reorder to place an assumption x at the end of the assumpiton list. *)
Ltac move_to_top x :=
  match reverse goal with
  | H : _ |- _ => try move x after H
  end.

(** relocate a hypothesis x so that the hypothesis can be selected first and
   pattern-matched by match goal. match goal with .. try to match hypothesis
   in opposite direction from bottom to top. *)
Ltac move_to_bottom x :=
  match goal with
  | H : _ |- _ => try move x after H
  end.

(** common cases where contradict can solve the goal *)
Ltac contradict_plus_eq_O :=
  match goal with
  | H:_+1 = 0 |- _ =>
    contradict H; lia
  | _ => eauto
  end.

(** Case tactic from Software Foundation *)
Tactic Notation "assert_eq" ident(x) constr(v) :=
  let H := fresh in
  assert (x = v) as H by reflexivity;
  clear H.

Tactic Notation "Case_aux" ident(x) constr(name) :=
  first [
    set (x := name); move_to_top x
  | assert_eq x name; move_to_top x
  | fail 1 "because we are working on a different case" ].

Tactic Notation "Case" constr(name) := Case_aux Case name.
Tactic Notation "SCase" constr(name) := Case_aux SCase name.
Tactic Notation "SSCase" constr(name) := Case_aux SSCase name.
Tactic Notation "SSSCase" constr(name) := Case_aux SSSCase name.
Tactic Notation "SSSSCase" constr(name) := Case_aux SSSSCase name.
Tactic Notation "SSSSSCase" constr(name) := Case_aux SSSSSCase name.
Tactic Notation "SSSSSSCase" constr(name) := Case_aux SSSSSSCase name.
Tactic Notation "SSSSSSSCase" constr(name) := Case_aux SSSSSSSCase name.

(** complete nat induction
   A theorem which we try to apply complete_nat_ind should be in the following form:
   forall (n:nat), (...)
   if the enclosed part is in form of forall (..), .., then it is impossible to apply
   complete_nat_ind. In that case, we make some modification to the enclosed part.
   forall (n:nat), (forall ... ) /\ True
   The modified propsition seperate the first forall and following forall*)

Theorem complete_nat_ind (P:nat->Prop):
  P O -> 
  (forall n:nat, (forall m:nat, m<n -> P m) -> P n) -> 
  (forall n:nat, P n).
Proof.
intros.
assert (forall (a b:nat), b<a -> P b).
  induction a; intros.
  inversion H1.
  apply H0.
  intros.
  apply IHa.
  lia.
eapply H1.
auto.
Qed.
