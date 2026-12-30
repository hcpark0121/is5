(** list_main.v
  - Author : Hyungchul Park

This file contains useful ltac operations on list. Since the inductive definition of sequent involves multiple instance of list, we encounter some issues regarding list properties. One of the properties is associativity. We may want to change the associativity of list concatenation operators to acquire desired form. The other property is that we have to consider possibilities of list structure given an equality of two lists. If each side of the equation is in a form of list concatenation, it may be crucial to see which part of list corresponds to which part of the other side. To automate tedious and repetitive works of resolving those issues, we developed ltacs which repeats and trys all the possibilities.

** contents
- list_eq_mismatch
- rewrite_list / rewrite_list_wts
- list_eq_mismatch_analysis
*)

Require Export List.
Require Export Stdlib.Program.Tactics.
Require Export Basic.

Notation "[ ]" := nil : list_scope.
Notation "[ x , .. , y ]" := (cons x .. (cons y []) ..) : list_scope.

(** ** list_eq_mismatch
   When we encounter an euqation of two lists which are in concatenated forms, 
   we can analyze this equation and split one of list so that parts of each side coincide. By coincidence, we mean that if we can cut list of left in the same sized pieces as we do right side.

Imagine two concatenated lists, given that l1++l2 = l3++l4
The below is one of possibilities. And we find the existence of l5 which satisfies l3++l5 = l1 and l5++l2=l4.
The other possibility is the existence of l5 which satisfies l1++l5=l3 and l2=l5++l4
<<
left side  : (---- l1 ------)++(---l2---)
right side : (--l3-)++(--------l4-------)
           : (--l3-)++(-l5--)++(---l2---)
>>
*)

Lemma list_eq_mismatch {A:Type} :
  forall (l1 l2 l3 l4:list A), l1++l2=l3++l4 ->
    (exists l5, l1++l5=l3 /\ l2=l5++l4) \/ 
    (exists l5, l3++l5=l1 /\ l5++l2=l4).
Proof.
  induction l1; simpl; intros.
  left; exists l3; simpl; auto.
  destruct l3.
  right; exists (a::l1); auto.
  simpl in H; inversion H.
  destruct (IHl1 l2 l3 l4 H2); destruct_conjs;
  [left|right]; exists H0; subst; auto.
Qed.

Lemma cons_nil_app {A:Type} :
  forall (a:A) (l:list A),
    a::[] ++ l = a::l.
Proof.
  simpl; auto.
Qed.

(** ** norm_list, norm_list_in, norm_list_all 
   normalizing means rewriting the list object so that the associativity of
   cons, concat operators are in default, consistent arrangement.
   After running norm_list, the goal must be without any parenthesis *)

Ltac norm_list :=
  repeat first [rewrite <- app_assoc|rewrite <- app_comm_cons];
  repeat rewrite cons_nil_app;
  repeat rewrite app_nil_l.

Ltac norm_list_in H :=
  repeat first [rewrite <- app_assoc in H|rewrite <- app_comm_cons in H];
  repeat rewrite cons_nil_app in H;
  repeat rewrite app_nil_l in H.

Ltac norm_list_all :=
  repeat first [rewrite <- app_assoc in *|rewrite <- app_comm_cons in *];
  repeat rewrite cons_nil_app in *;
  repeat rewrite app_nil_l in *.

(** testing lemmas *)
Lemma norm_list_test1 {A:Type}:
  forall (a b c d:A) (l1 l2 l3 l4:list A),
    nil++a::nil++(l1++[b]++l2) = a::l1++b::l2.
Proof.
  intros; norm_list; auto.
Qed.

Lemma norm_list_test2 {A:Type}:
  forall (a b c d:A) (l1 l2 l3 l4:list A),
    []++[]++[a]++[b]++[c]++[d] = a::b::c::d::[].
Proof.
  intros; norm_list.
  auto.
Qed.

Lemma norm_list_test3 {A:Type}:
  forall (a b c d:A) (l1 l2 l3 l4:list A),
    l1++(([a]++b::l2)++l3++[])++l4 = l1++a::b::l2++l3++l4 -> True.
Proof.
  intros; norm_list_all.
  auto.
Qed.

(** ** rewrite_list
   rewrite_list tactic changes the associativity of a list into all possible forms.
   And if the structure is matched with scheme which is a list consisting of 0 or 1,
   the tactic try to solve by tac.
   By using rewrite_list, we may automate repeating rewrite tactic on a list object. 
   For example, given a concatenated list of the form below,
<< 
   (a::l1++b::l2++c::d::l3++l4)
>>
   we may want to change the operator associativity so as to get
<<
   [a] ++ ((l1++[b]++l2) ++ c :: ([d] ++ l3) ++ l4 
>> 
   which complies the assoc scheme of [1, 1, 0, 1, 1].

   tac argument to rewrite_list ltac will be executed as we encounter a possible form of associativity which complies the assoc scheme. If the tac failed to solve the current goal, this ltac will continue formulating another form of assoc or exhaust all the possibilities.
*)

Ltac rewrite_list l scheme tac :=
  match scheme with
  | [1] => match l with
           | nil => fail
           | _ => try solve [tac] (*terminal case*)
           end
  (* 0 must match with the first formula, rewrite may never have a formula at the beginning *)
  | 0::?h::?t =>
      match l with
      | ?a::?l1 => rewrite_list l1 (h::t) tac
      end
  | 1::?h::?t =>
    try solve [
      (* try to match with current struct *)
      match l with
      | ?l1++?l2 => rewrite_list l2 (h::t) tac
      end |
      (* try to place nil at the head and match it with the 1 in scheme *)
      (* use try solve to undo the rewrite *)
      match l with
      | ?l1 => try solve [
                 replace l1 with ([]++l1);
                 [|simpl; reflexivity];
                 rewrite_list l1 (h::t) tac]
      end |
      (* if the above matching fails, try to modify the struct by replace tactics *)
      match l with (* only one of these patterns will match *)
      | ?a::?l1 => replace (a::l1) with ([a]++l1);
                   [|norm_list; reflexivity]; rewrite_list ([a]++l1) scheme tac
      | ?l1++?l2++?l3 => replace (l1++l2++l3) with ((l1++l2)++l3);
                         [|norm_list; reflexivity]; 
                         rewrite_list ((l1++l2)++l3) scheme tac
      | ?l1++?a::?l2 => replace (l1++a::l2) with ((l1++[a])++l2);
                        [|norm_list; reflexivity];
                        rewrite_list ((l1++[a])++l2) scheme tac
      end]
  | _ => idtac
  end.

Lemma rewrite_list_test1 {A:Type}:
  forall (a b c d:A) (l1 l2 l3 l4 ll:list A),
    [a] ++ ((l1 ++ [b]) ++ l2) ++ c :: ([d] ++ l3) ++ l4 = ll ->
      []++a::l1++b::l2++c::d::l3++l4 = ll.
Proof.
  intros; simpl.
  let tac1 := (subst; reflexivity) in
  rewrite_list (a::l1++b::l2++c::d::l3++l4) [1,1,0,1,1] tac1. 
Qed.

(** ** rewrite_list_wts 
   The ltac doesn't try again after first failure at terminal case
   since tac argument is not enclosed by 'try solve'.
   Because rewrite_list_wts doesn't try to solve the goal, we may use the ltac to proceed
   steps of solving goal and see the intermediate result. This tatic doesn't require tac arugment to solve the goal but to succeed. (See the distinction between solve and succeed)
   On the other hand, if we use rewrite_list, then we are force to solve the goal in the tac code. Otherwise, the ltac will continue formulating another assoc form.
*)

Ltac rewrite_list_wts l scheme tac :=
  match scheme with
  | [1] => match l with
           | nil => fail
           | _ => tac (*terminal case*)
           end
  (* 0 must match with the first formula, rewrite may never have a formula at the beginning *)
  | 0::?h::?t =>
      match l with
      | ?a::?l1 => rewrite_list_wts l1 (h::t) tac
      end
  | 1::?h::?t =>
    first [
      (* try to match with current struct *)
      match l with
      | ?l1++?l2 => rewrite_list_wts l2 (h::t) tac
      end |
      match l with
      | ?l1 => replace l1 with ([]++l1);
               [|simpl; reflexivity];
               rewrite_list_wts l1 (h::t) tac
      end |
      (* if the above matching fails, try to modify the struct by replace tactics *)
      match l with (* only one of these patterns will match *)
      | ?a::?l1 => replace (a::l1) with ([a]++l1);
                   [|norm_list; reflexivity];
                   rewrite_list_wts ([a]++l1) scheme tac
      | ?l1++?l2++?l3 => replace (l1++l2++l3) with ((l1++l2)++l3);
                         [|norm_list; reflexivity]; 
                         rewrite_list_wts ((l1++l2)++l3) scheme tac
      | ?l1++?a::?l2 => replace (l1++a::l2) with ((l1++[a])++l2);
                        [|norm_list; reflexivity];
                        rewrite_list_wts ((l1++[a])++l2) scheme tac
      end]
  | _ => fail
  end.


(** ** rewrite_list_in, rewrite_list_wts_in
   These ltacs are exactly the same as rewrite_list, rewrite_list_wts ltacs. But, argument l to these ltacs can be in assumption not in the goal.*)

Ltac rewrite_list_in H l scheme tac :=
  match scheme with
  | [1] => match l with
           | nil => fail
           | _ => try solve [tac] (*terminal case*)
           end
  (* 0 must match with the first formula, rewrite may never have a formula at the beginning *)
  | 0::?h::?t =>
      match l with
      | ?a::?l1 => rewrite_list_in H l1 (h::t) tac
      end
  | 1::?h::?t =>
    try solve [
      (* try to match with current struct *)
      match l with
      | ?l1++?l2 => rewrite_list_in H l2 (h::t) tac
      end |
      (* try to place nil at the head and match it with the 1 in scheme *)
      (* use try solve to undo the rewrite *)
      match l with
      | ?l1 => try solve [
                 replace l1 with ([]++l1) in H;
                 [|simpl; reflexivity];
                 rewrite_list_in H l1 (h::t) tac]
      end |
      (* if the above matching fails, try to modify the struct by replace tactics *)
      match l with (* only one of these patterns will match *)
      | ?a::?l1 => replace (a::l1) with ([a]++l1) in H;
                   [|norm_list; reflexivity]; rewrite_list_in H ([a]++l1) scheme tac
      | ?l1++?l2++?l3 => replace (l1++l2++l3) with ((l1++l2)++l3) in H;
                         [|norm_list; reflexivity]; 
                         rewrite_list_in H ((l1++l2)++l3) scheme tac
      | ?l1++?a::?l2 => replace (l1++a::l2) with ((l1++[a])++l2) in H;
                        [|norm_list; reflexivity];
                        rewrite_list_in H ((l1++[a])++l2) scheme tac
      end]
  | _ => idtac
  end.

Ltac rewrite_list_wts_in H l scheme tac :=
  match scheme with
  | [1] => match l with
           | nil => fail
           | _ => tac (*terminal case*)
           end
  (* 0 must match with the first formula, rewrite may never have a formula at the beginning *)
  | 0::?h::?t =>
      match l with
      | ?a::?l1 => rewrite_list_wts_in H l1 (h::t) tac
      end
  | 1::?h::?t =>
    first [
      (* try to match with current struct *)
      match l with
      | ?l1++?l2 => rewrite_list_wts_in H l2 (h::t) tac
      end |
      match l with
      | ?l1 => replace l1 with ([]++l1) in H;
               [|simpl; reflexivity];
               rewrite_list_wts_in H l1 (h::t) tac
      end |
      (* if the above matching fails, try to modify the struct by replace tactics *)
      match l with (* only one of these patterns will match *)
      | ?a::?l1 => replace (a::l1) with ([a]++l1) in H;
                   [|norm_list; reflexivity];
                   rewrite_list_wts_in H ([a]++l1) scheme tac
      | ?l1++?l2++?l3 => replace (l1++l2++l3) with ((l1++l2)++l3) in H;
                         [|norm_list; reflexivity]; 
                         rewrite_list_wts_in H ((l1++l2)++l3) scheme tac
      | ?l1++?a::?l2 => replace (l1++a::l2) with ((l1++[a])++l2) in H;
                        [|norm_list; reflexivity];
                        rewrite_list_wts_in H ((l1++[a])++l2) scheme tac
      end]
  | _ => fail
  end.


Lemma head_cons {A:Type} : forall (a : A) (l : list A),
  a :: l = [a] ++ l.
Proof.
  induction l; auto.
Qed.

(** ** list_eq_mismatch_analysis 
   As we have seen list_eq_mismatch, it is often required to resolve equation of concatenated lists issue. And this issue isn't limited to simple equation as
<<
l1++l2 = l3++l4
>>
But, the same issue must be resolved when it comes to complex concatenated forms.

This ltac repeats applying list_eq_mismatch to resolve all at once. This ltac will analyze all the equations in assumption and generates possibilities where new list introduced by existence. It doesn't require any argument which solves goal or succeeds in applying tatics. It will help you to work out all the possible cases where the issue is gone.
*)

Ltac list_eq_mismatch_analysis :=
  norm_list_all;
  match goal with
  | H': ?a::?l1 = [] |- _ => inversion H'
  | H': [] = ?a::?l1 |- _ => inversion H'
  | H': ?a::?l1 = ?b::?l2 |- _ => inversion H'; subst; clear H'
  | H': ?l1++?l2 = ?l1++?l4 |- _ => eapply app_inv_head in H'
  | H': ?a::?l1 = ?l2++?l3 |- _ => destruct l2; [| rewrite <- app_comm_cons in H'; inversion H'; clear H']; subst
  | H': _++_ = _::_ |- _ => symmetry in H'
  | H': ?l1++?l2 = ?l3++?l4 |- _ => destruct (list_eq_mismatch l1 l2 l3 l4 H'); destruct_conjs; subst; clear H'
  | H': ?a::?l1 = ?l2 |- _ => destruct l2
  | H': _ = _::_ |- _ => symmetry in H'
  | H': _ |- _ => idtac
  end; simpl in *.

Hint Resolve in_or_app.
Hint Resolve in_eq.

Lemma list_eq_mismatch_test1 {A:Type}:
  forall (a b c d:A) (l1 l2 l3 l4 ll:list A),
    a::l1++b::l2 = l3++c::l4++[d] -> (a=c \/ a=d \/ In a l3 \/ In a l4) /\
      (b=c \/ b=d \/ In b l3 \/ In b l4).
Proof.
  intros.
  repeat list_eq_mismatch_analysis; split; eauto 40.
  destruct H; simpl in *; inversion H3.
  destruct H0; simpl in *; inversion H3.
Qed.

Ltac test_if_eq_ltac A B :=
  try (assert (A=B) as Htest1; [auto|]; clear Htest1).

Lemma test_if_eq_ltac_test :
  forall (a b:nat), True.
Proof.
  intros.
  test_if_eq_ltac a b.
  test_if_eq_ltac a a.
  auto.
Qed.

