(** sequent.v
- Author : Hyungchul Park

This file includes inductive definitions of formula and sequent. Each constructor of seq corresponds to the inference rules of the proof system.
There are defined some variations of the sequent definition of sequent. seqn is exactly the same except for the natural number term which indicates the size of proof tree. seqle also has a natural number term in its definition and the number guarantees that the proof tree size is less than or equal to that number.

This script file also includes proof of equivalence between seq and its variations.
*)

Require Export list_mani.
Require Export Coq.Program.Tactics.

(** ** Formula
   inductive definition of formula *)
Inductive formula : Set :=
| f_top : formula
| f_p : nat -> formula
| f_bot : formula
| f_conj : formula -> formula -> formula
| f_disj : formula -> formula -> formula
| f_imp : formula -> formula -> formula
| f_box : formula -> formula
| f_dia : formula -> formula.

(** context, frame are merely lists of formula and context, respectively. *)
Definition context := list formula.
Definition frame := list context.

(** ** Sequent
   In each premise of the rules, the formulas of interest appear in the middle of
   context or frame list. *)
Inductive seq : frame -> context -> context -> formula -> Prop :=
| seq_top : forall (f:frame) (g l:context),
    seq f g l f_top

| seq_id1 : forall (f:frame) (g l1 l2:context) (p:nat),
    seq f g (l1 ++ ((f_p p) :: l2)) (f_p p) 
| seq_id2 : forall (f:frame) (g1 g2 l:context) (p:nat),
    seq f (g1 ++ ((f_p p) :: g2)) l (f_p p) 

| seq_bot1 : forall (f:frame) (g l1 l2:context) (C:formula),
    seq f g (l1 ++ (f_bot :: l2)) C
| seq_bot2 : forall (f:frame) (g1 g2 l:context) (C:formula),
    seq f (g1 ++ (f_bot :: g2)) l C
| seq_bot3 : forall (f1 f2:frame) (p1 p2 g l:context) (C:formula),
    seq (f1 ++ ((p1 ++ (f_bot :: p2)) :: f2)) g l C

| seq_conj_l1 : forall (f:frame) (g l1 l2:context) (A B C:formula),
    seq f g (l1 ++ (A :: B :: l2)) C -> 
      seq f g (l1 ++ ((f_conj A B) :: l2)) C
| seq_conj_l2 : forall (f:frame) (g1 g2 l:context) (A B C:formula),
    seq f (g1 ++ (A :: B :: g2)) l  C ->
      seq f (g1 ++ ((f_conj A B) :: g2)) l C
| seq_conj_l3 : forall (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seq (f1 ++ ((p1 ++ (A :: B :: p2)) :: f2)) g l C ->
      seq (f1 ++ ((p1 ++ ((f_conj A B) :: p2)) :: f2)) g l C 

| seq_conj_r : forall (f:frame) (g l:context) (A B:formula),
    seq f g l A -> seq f g l B ->
      seq f g l (f_conj A B)

| seq_disj_l1 : forall (f:frame) (g l1 l2:context) (A B C:formula),
    seq f g (l1 ++ (A :: l2)) C -> seq f g (l1 ++ (B :: l2)) C
      -> seq f g (l1 ++ ((f_disj A B) :: l2)) C
| seq_disj_l2a : forall (f:frame) (g1 g2 l:context) (A B C:formula),
    seq f (g1 ++ ((f_disj A B)::g2)) (A :: l) C ->
    seq f (g1 ++ ((f_disj A B)::g2)) (B :: l) C
      -> seq f (g1 ++ ((f_disj A B)::g2)) l C
| seq_disj_l2b : forall (f1 f2:frame) (p g1 g2 l:context) (A B C:formula),
    seq (f1 ++ ((A :: p) :: f2)) (g1 ++ ((f_disj A B)::g2)) l C -> 
    seq (f1 ++ ((B :: p) :: f2)) (g1 ++ ((f_disj A B)::g2)) l C -> 
      seq (f1 ++ (p :: f2)) (g1 ++ ((f_disj A B)::g2)) l C
| seq_disj_l3 : forall (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seq (f1 ++ ((p1 ++ (A :: p2)) :: f2)) g l C ->
    seq (f1 ++ ((p1 ++ (B :: p2)) :: f2)) g l C ->
      seq (f1 ++ ((p1 ++ ((f_disj A B) :: p2)) :: f2)) g l C

| seq_disj_ra : forall (f:frame) (g l:context) (A B:formula),
    seq f g l A -> 
      seq f g l (f_disj A B)
| seq_disj_rb : forall (f:frame) (g l:context) (A B:formula),
    seq f g l B -> 
      seq f g l (f_disj A B)

| seq_imp_l1 : forall (f:frame) (g l1 l2:context) (A B C:formula),
    seq f g (l1 ++ ((f_imp A B) :: l2)) A -> 
      seq f g (l1 ++ (B :: l2)) C ->
        seq f g (l1 ++ ((f_imp A B)::l2)) C
| seq_imp_l2a : forall (f:frame) (g1 g2 l:context) (A B C:formula),
    seq f (g1 ++ ((f_imp A B)::g2)) l A -> 
      seq f (g1 ++ ((f_imp A B)::g2)) (B::l) C -> 
        seq f (g1 ++ ((f_imp A B)::g2)) l C
| seq_imp_l2b : forall (f1 f2:frame) (p g1 g2 l:context) (A B C:formula),
    seq (f1 ++ (l::f2)) (g1 ++ ((f_imp A B)::g2)) p A -> 
      seq (f1 ++ ((B::p)::f2)) (g1 ++ ((f_imp A B)::g2)) l C -> 
        seq (f1 ++ (p::f2)) (g1 ++ ((f_imp A B)::g2)) l C
| seq_imp_l3 : forall (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seq (f1 ++ (l::f2)) g (p1++ ((f_imp A B)::p2)) A ->
    seq (f1 ++ ((p1++ (B::p2))::f2)) g l C ->
      seq (f1 ++ ((p1++ ((f_imp A B)::p2))::f2)) g l C

| seq_imp_r : forall (f:frame) (g l:context) (A B:formula),
    seq f g (A::l) B -> 
      seq f g l (f_imp A B)

| seq_box_l1 : forall (f:frame) (g l1 l2:context) (A C:formula),
    seq f (A::g) (l1++l2) C -> 
      seq f g (l1++((f_box A)::l2)) C
| seq_box_l2 : forall (f:frame) (g1 g2 l:context) (A C:formula),
    seq f (A::g1++g2) l C -> 
      seq f (g1 ++ ((f_box A)::g2)) l C
| seq_box_l3 : forall (f1 f2:frame) (p1 p2 g l:context) (A C:formula),
    seq (f1 ++ ((p1 ++p2)::f2)) (A :: g) l C ->
      seq (f1 ++ ((p1 ++ ((f_box A)::p2))::f2)) g l C

| seq_box_r : forall (f:frame) (g l:context) (A:formula),
    seq (l::f) g [] A ->
      seq f g l (f_box A)

| seq_dia_l1 : forall (f:frame) (g l1 l2:context) (A C:formula),
    seq ([A] :: f) g (l1++l2) C ->
      seq f g (l1 ++ ((f_dia A)::l2)) C
| seq_dia_l2 : forall (f:frame) (g1 g2 l:context) (A C:formula),
    seq ([A] :: f) (g1++g2) l C ->
      seq f (g1++((f_dia A)::g2)) l C
| seq_dia_l3 : forall (f1 f2:frame) (p1 p2 g l:context) (A C:formula),
    seq ([A]::f1++(p1++p2)::f2) g l C ->
      seq (f1 ++ ((p1++((f_dia A)::p2))::f2)) g l C

| seq_dia_ra : forall (f:frame) (g l:context) (A:formula),
    seq f g l A ->
      seq f g l (f_dia A)
| seq_dia_rb : forall (f1 f2:frame) (p g l:context) (A:formula),
    seq (f1 ++ (l::f2)) g p A ->
      seq (f1 ++ (p::f2)) g l (f_dia A).

(** ** seqn
   Another definition of sequent with derivation size. Derivation size is defined as the
   sum of total rule applications in the derivation tree. We have equivalence relation
   between seq and seqn. *)
Inductive seqn : nat -> frame -> context -> context -> formula -> Prop :=
| seqn_top : forall (f:frame) (g l:context),
    seqn O f g l f_top

| seqn_id1 : forall (f:frame) (g l1 l2:context) (p:nat),
    seqn O f g (l1 ++ ((f_p p) :: l2)) (f_p p) 
| seqn_id2 : forall (f:frame) (g1 g2 l:context) (p:nat),
    seqn O f (g1 ++ ((f_p p) :: g2)) l (f_p p) 

| seqn_bot1 : forall (f:frame) (g l1 l2:context) (C:formula),
    seqn O f g (l1 ++ (f_bot :: l2)) C
| seqn_bot2 : forall (f:frame) (g1 g2 l:context) (C:formula),
    seqn O f (g1 ++ (f_bot :: g2)) l C
| seqn_bot3 : forall (f1 f2:frame) (p1 p2 g l:context) (C:formula),
    seqn O (f1 ++ ((p1 ++ (f_bot :: p2)) :: f2)) g l C

| seqn_conj_l1 : forall (n:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqn n f g (l1 ++ (A :: B :: l2)) C -> 
      seqn (n+1) f g (l1 ++ ((f_conj A B) :: l2)) C
| seqn_conj_l2 : forall (n:nat) (f:frame) (g1 g2 l:context) (A B C:formula),
    seqn n f (g1 ++ (A :: B :: g2)) l  C ->
      seqn (n+1) f (g1 ++ ((f_conj A B) :: g2)) l C
| seqn_conj_l3 : forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seqn n (f1 ++ ((p1 ++ (A :: B :: p2)) :: f2)) g l C ->
      seqn (n+1) (f1 ++ ((p1 ++ ((f_conj A B) :: p2)) :: f2)) g l C 

| seqn_conj_r : forall (n1 n2:nat) (f:frame) (g l:context) (A B:formula),
    seqn n1 f g l A -> seqn n2 f g l B ->
      seqn (n1+n2+1) f g l (f_conj A B)

| seqn_disj_l1 : forall (n1 n2:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqn n1 f g (l1 ++ (A :: l2)) C -> seqn n2 f g (l1 ++ (B :: l2)) C
      -> seqn (n1+n2+1) f g (l1 ++ ((f_disj A B) :: l2)) C
| seqn_disj_l2a : forall (n1 n2:nat) (f:frame) (g1 g2 l:context) (A B C:formula),
    seqn n1 f (g1 ++ ((f_disj A B)::g2)) (A :: l) C ->
    seqn n2 f (g1 ++ ((f_disj A B)::g2)) (B :: l) C
      -> seqn (n1+n2+1) f (g1 ++ ((f_disj A B)::g2)) l C
| seqn_disj_l2b : forall (n1 n2:nat) (f1 f2:frame) (p g1 g2 l:context) (A B C:formula),
    seqn n1 (f1 ++ ((A :: p) :: f2)) (g1 ++ ((f_disj A B)::g2)) l C -> 
    seqn n2 (f1 ++ ((B :: p) :: f2)) (g1 ++ ((f_disj A B)::g2)) l C -> 
      seqn (n1+n2+1) (f1 ++ (p :: f2)) (g1 ++ ((f_disj A B)::g2)) l C
| seqn_disj_l3 : forall (n1 n2:nat) (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seqn n1 (f1 ++ ((p1 ++ (A :: p2)) :: f2)) g l C ->
    seqn n2 (f1 ++ ((p1 ++ (B :: p2)) :: f2)) g l C ->
      seqn (n1+n2+1) (f1 ++ ((p1 ++ ((f_disj A B) :: p2)) :: f2)) g l C

| seqn_disj_ra : forall (n:nat) (f:frame) (g l:context) (A B:formula),
    seqn n f g l A -> 
      seqn (n+1) f g l (f_disj A B)
| seqn_disj_rb : forall (n:nat) (f:frame) (g l:context) (A B:formula),
    seqn n f g l B -> 
      seqn (n+1) f g l (f_disj A B)

| seqn_imp_l1 : forall (n1 n2:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqn n1 f g (l1 ++ ((f_imp A B) :: l2)) A -> 
      seqn n2 f g (l1 ++ (B :: l2)) C ->
        seqn (n1+n2+1) f g (l1 ++ ((f_imp A B)::l2)) C
| seqn_imp_l2a : forall (n1 n2:nat) (f:frame) (g1 g2 l:context) (A B C:formula),
    seqn n1 f (g1 ++ ((f_imp A B)::g2)) l A -> 
      seqn n2 f (g1 ++ ((f_imp A B)::g2)) (B::l) C -> 
        seqn (n1+n2+1) f (g1 ++ ((f_imp A B)::g2)) l C
| seqn_imp_l2b : forall (n1 n2:nat) (f1 f2:frame) (p g1 g2 l:context) (A B C:formula),
    seqn n1 (f1 ++ (l::f2)) (g1 ++ ((f_imp A B)::g2)) p A -> 
      seqn n2 (f1 ++ ((B::p)::f2)) (g1 ++ ((f_imp A B)::g2)) l C -> 
        seqn (n1+n2+1) (f1 ++ (p::f2)) (g1 ++ ((f_imp A B)::g2)) l C
| seqn_imp_l3 : forall (n1 n2:nat) (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seqn n1 (f1 ++ (l::f2)) g (p1++ ((f_imp A B)::p2)) A ->
    seqn n2 (f1 ++ ((p1++ (B::p2))::f2)) g l C ->
      seqn (n1+n2+1) (f1 ++ ((p1++ ((f_imp A B)::p2))::f2)) g l C

| seqn_imp_r : forall (n:nat) (f:frame) (g l:context) (A B:formula),
    seqn n f g (A::l) B -> 
      seqn (n+1) f g l (f_imp A B)

| seqn_box_l1 : forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqn n f (A::g) (l1++l2) C -> 
      seqn (n+1) f g (l1++((f_box A)::l2)) C
| seqn_box_l2 : forall (n:nat) (f:frame) (g1 g2 l:context) (A C:formula),
    seqn n f (A::g1++g2) l C -> 
      seqn (n+1) f (g1 ++ ((f_box A)::g2)) l C
| seqn_box_l3 : forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (A C:formula),
    seqn n (f1 ++ ((p1 ++p2)::f2)) (A :: g) l C ->
      seqn (n+1) (f1 ++ ((p1 ++ ((f_box A)::p2))::f2)) g l C

| seqn_box_r : forall (n:nat) (f:frame) (g l:context) (A:formula),
    seqn n (l::f) g [] A ->
      seqn (n+1) f g l (f_box A)

| seqn_dia_l1 : forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqn n ([A] :: f) g (l1++l2) C ->
      seqn (n+1) f g (l1 ++ ((f_dia A)::l2)) C
| seqn_dia_l2 : forall (n:nat) (f:frame) (g1 g2 l:context) (A C:formula),
    seqn n ([A] :: f) (g1++g2) l C ->
      seqn (n+1) f (g1++((f_dia A)::g2)) l C
| seqn_dia_l3 : forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (A C:formula),
    seqn n ([A]::f1++(p1++p2)::f2) g l C ->
      seqn (n+1) (f1 ++ ((p1++((f_dia A)::p2))::f2)) g l C

| seqn_dia_ra : forall (n:nat) (f:frame) (g l:context) (A:formula),
    seqn n f g l A ->
      seqn (n+1) f g l (f_dia A)
| seqn_dia_rb : forall (n:nat) (f1 f2:frame) (p g l:context) (A:formula),
    seqn n (f1 ++ (l::f2)) g p A ->
      seqn (n+1) (f1 ++ (p::f2)) g l (f_dia A).

Hint Constructors seq.
Hint Constructors seqn.

(** sound and complete relation between seq and seqn *)
Theorem seq_seqn:
  forall (f:frame) (g l:context) (C:formula),
    seq f g l C -> exists n, seqn n f g l C.
Proof.
  intros f g l C H.
  induction H; destruct_conjs; eauto.
Qed.

Theorem seqn_seq:
  forall (n:nat) (f:frame) (g l:context) (C:formula),
    seqn n f g l C -> seq f g l C.
Proof.
  intros n f g l C H.
  induction H; eauto.
Qed.

Hint Resolve seq_seqn seqn_seq.

(** ** seqle
   seqle is another definition which is from the following defition :

   seqle n f g l C   iff  there is a nat m s.t. seqn m f g l C  and  m<=n

   In order to apply inversion or induction tatic on seqle, we have inductive defition instead of the direct interpretation of the defintion above. *)
Inductive seqle : nat -> frame -> context -> context -> formula -> Prop :=
| seqle_top : forall (n:nat) (f:frame) (g l:context),
    seqle n f g l f_top

| seqle_id1 : forall (n:nat) (f:frame) (g l1 l2:context) (p:nat),
    seqle n f g (l1 ++ ((f_p p) :: l2)) (f_p p) 
| seqle_id2 : forall (n:nat) (f:frame) (g1 g2 l:context) (p:nat),
    seqle n f (g1 ++ ((f_p p) :: g2)) l (f_p p) 

| seqle_bot1 : forall (n:nat) (f:frame) (g l1 l2:context) (C:formula),
    seqle n f g (l1 ++ (f_bot :: l2)) C
| seqle_bot2 : forall (n:nat) (f:frame) (g1 g2 l:context) (C:formula),
    seqle n f (g1 ++ (f_bot :: g2)) l C
| seqle_bot3 : forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (C:formula),
    seqle n (f1 ++ ((p1 ++ (f_bot :: p2)) :: f2)) g l C

| seqle_conj_l1 : forall (n:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqle n f g (l1 ++ (A :: B :: l2)) C -> 
      seqle (n+1) f g (l1 ++ ((f_conj A B) :: l2)) C
| seqle_conj_l2 : forall (n:nat) (f:frame) (g1 g2 l:context) (A B C:formula),
    seqle n f (g1 ++ (A :: B :: g2)) l  C ->
      seqle (n+1) f (g1 ++ ((f_conj A B) :: g2)) l C
| seqle_conj_l3 : forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seqle n (f1 ++ ((p1 ++ (A :: B :: p2)) :: f2)) g l C ->
      seqle (n+1) (f1 ++ ((p1 ++ ((f_conj A B) :: p2)) :: f2)) g l C 

| seqle_conj_r : forall (n1 n2:nat) (f:frame) (g l:context) (A B:formula),
    seqle n1 f g l A -> seqle n2 f g l B ->
      seqle (n1+n2+1) f g l (f_conj A B)

| seqle_disj_l1 : forall (n1 n2:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqle n1 f g (l1 ++ (A :: l2)) C -> seqle n2 f g (l1 ++ (B :: l2)) C
      -> seqle (n1+n2+1) f g (l1 ++ ((f_disj A B) :: l2)) C
| seqle_disj_l2a : forall (n1 n2:nat) (f:frame) (g1 g2 l:context) (A B C:formula),
    seqle n1 f (g1 ++ ((f_disj A B)::g2)) (A :: l) C ->
    seqle n2 f (g1 ++ ((f_disj A B)::g2)) (B :: l) C
      -> seqle (n1+n2+1) f (g1 ++ ((f_disj A B)::g2)) l C
| seqle_disj_l2b : forall (n1 n2:nat) (f1 f2:frame) (p g1 g2 l:context) (A B C:formula),
    seqle n1 (f1 ++ ((A :: p) :: f2)) (g1 ++ ((f_disj A B)::g2)) l C -> 
    seqle n2 (f1 ++ ((B :: p) :: f2)) (g1 ++ ((f_disj A B)::g2)) l C -> 
      seqle (n1+n2+1) (f1 ++ (p :: f2)) (g1 ++ ((f_disj A B)::g2)) l C
| seqle_disj_l3 : forall (n1 n2:nat) (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seqle n1 (f1 ++ ((p1 ++ (A :: p2)) :: f2)) g l C ->
    seqle n2 (f1 ++ ((p1 ++ (B :: p2)) :: f2)) g l C ->
      seqle (n1+n2+1) (f1 ++ ((p1 ++ ((f_disj A B) :: p2)) :: f2)) g l C

| seqle_disj_ra : forall (n:nat) (f:frame) (g l:context) (A B:formula),
    seqle n f g l A -> 
      seqle (n+1) f g l (f_disj A B)
| seqle_disj_rb : forall (n:nat) (f:frame) (g l:context) (A B:formula),
    seqle n f g l B -> 
      seqle (n+1) f g l (f_disj A B)

| seqle_imp_l1 : forall (n1 n2:nat) (f:frame) (g l1 l2:context) (A B C:formula),
    seqle n1 f g (l1 ++ ((f_imp A B) :: l2)) A -> 
      seqle n2 f g (l1 ++ (B :: l2)) C ->
        seqle (n1+n2+1) f g (l1 ++ ((f_imp A B)::l2)) C
| seqle_imp_l2a : forall (n1 n2:nat) (f:frame) (g1 g2 l:context) (A B C:formula),
    seqle n1 f (g1 ++ ((f_imp A B)::g2)) l A -> 
      seqle n2 f (g1 ++ ((f_imp A B)::g2)) (B::l) C -> 
        seqle (n1+n2+1) f (g1 ++ ((f_imp A B)::g2)) l C
| seqle_imp_l2b : forall (n1 n2:nat) (f1 f2:frame) (p g1 g2 l:context) (A B C:formula),
    seqle n1 (f1 ++ (l::f2)) (g1 ++ ((f_imp A B)::g2)) p A -> 
      seqle n2 (f1 ++ ((B::p)::f2)) (g1 ++ ((f_imp A B)::g2)) l C -> 
        seqle (n1+n2+1) (f1 ++ (p::f2)) (g1 ++ ((f_imp A B)::g2)) l C
| seqle_imp_l3 : forall (n1 n2:nat) (f1 f2:frame) (p1 p2 g l:context) (A B C:formula),
    seqle n1 (f1 ++ (l::f2)) g (p1++ ((f_imp A B)::p2)) A ->
    seqle n2 (f1 ++ ((p1++ (B::p2))::f2)) g l C ->
      seqle (n1+n2+1) (f1 ++ ((p1++ ((f_imp A B)::p2))::f2)) g l C

| seqle_imp_r : forall (n:nat) (f:frame) (g l:context) (A B:formula),
    seqle n f g (A::l) B -> 
      seqle (n+1) f g l (f_imp A B)

| seqle_box_l1 : forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqle n f (A::g) (l1++l2) C -> 
      seqle (n+1) f g (l1++((f_box A)::l2)) C
| seqle_box_l2 : forall (n:nat) (f:frame) (g1 g2 l:context) (A C:formula),
    seqle n f (A::g1++g2) l C -> 
      seqle (n+1) f (g1 ++ ((f_box A)::g2)) l C
| seqle_box_l3 : forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (A C:formula),
    seqle n (f1 ++ ((p1 ++p2)::f2)) (A :: g) l C ->
      seqle (n+1) (f1 ++ ((p1 ++ ((f_box A)::p2))::f2)) g l C

| seqle_box_r : forall (n:nat) (f:frame) (g l:context) (A:formula),
    seqle n (l::f) g [] A ->
      seqle (n+1) f g l (f_box A)

| seqle_dia_l1 : forall (n:nat) (f:frame) (g l1 l2:context) (A C:formula),
    seqle n ([A] :: f) g (l1++l2) C ->
      seqle (n+1) f g (l1 ++ ((f_dia A)::l2)) C
| seqle_dia_l2 : forall (n:nat) (f:frame) (g1 g2 l:context) (A C:formula),
    seqle n ([A] :: f) (g1++g2) l C ->
      seqle (n+1) f (g1++((f_dia A)::g2)) l C
| seqle_dia_l3 : forall (n:nat) (f1 f2:frame) (p1 p2 g l:context) (A C:formula),
    seqle n ([A]::f1++(p1++p2)::f2) g l C ->
      seqle (n+1) (f1 ++ ((p1++((f_dia A)::p2))::f2)) g l C

| seqle_dia_ra : forall (n:nat) (f:frame) (g l:context) (A:formula),
    seqle n f g l A ->
      seqle (n+1) f g l (f_dia A)
| seqle_dia_rb : forall (n:nat) (f1 f2:frame) (p g l:context) (A:formula),
    seqle n (f1 ++ (l::f2)) g p A ->
      seqle (n+1) (f1 ++ (p::f2)) g l (f_dia A).

Hint Constructors seqle.

(** The ltac try to solve the goal by applying all the possible seqn rules. 
   For premises of the seqn infer rules, the ltac try to solve by running tac_a and tac_b.
   tac_a for left premise of infer rules. And tac_b for right one.
   If there's one premise, then the ltac only runs tac_a for the premise. *)

Ltac tryall_seqn_constr tac_a tac_b :=
let tac1 := 
  solve [
    eapply seqn_id1|
    eapply seqn_bot1|
    eapply seqn_conj_l1; tac_a|
    eapply seqn_disj_l1; [tac_a|tac_b]|
    eapply seqn_imp_l1; [tac_a|tac_b]|
    eapply seqn_box_l1; tac_a |
    eapply seqn_dia_l1; tac_a] in

let tac2 :=
  solve [
    eapply seqn_id2|
    eapply seqn_bot2|
    eapply seqn_conj_l2; tac_a|
    eapply seqn_disj_l2a; [tac_a| tac_b]|
    eapply seqn_imp_l2a; [tac_a|tac_b]|
    eapply seqn_box_l2; tac_a|
    eapply seqn_dia_l2; tac_a] in

let tac33 :=
  solve [ 
    eapply seqn_bot3|
    eapply seqn_conj_l3; tac_a|
    eapply seqn_disj_l3; [tac_a|tac_b]|
    eapply seqn_imp_l3; [tac_a|tac_b]|
    eapply seqn_box_l3; tac_a|
    eapply seqn_dia_l3; tac_a] in

let tac3 :=
  (idtac; match goal with
  | |- seqn _ (_++?pp::_) _ _ _ => try solve [rewrite_list pp [1,0,1] tac33]
  end; idtac)
in

let tac44 :=
  solve [
    eapply seqn_disj_l2b; [tac_a| tac_b]|
    eapply seqn_imp_l2b; [tac_a | tac_b]] in

let tac4 :=
  (idtac; match goal with
  | |- seqn _ ?ff (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    try solve [rewrite_list ff [1,0,1] tac44]
  | |- seqn _ ?ff (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC =>
    try solve [rewrite_list ff [1,0,1] tac44]
  end; idtac)
in

let tac5 :=
  solve [eapply seqn_dia_rb; tac_a]
in

  match goal with
  | |- seqn _ _ _ _ f_top =>
    try solve [eapply seqn_top]
  | |- seqn _ _ _ _ (f_conj ?AA ?BB) =>
    try solve [eapply seqn_conj_r; [tac_a| tac_b]]
  | |- seqn _ _ _ _ (f_disj ?AA ?BB) =>
    try solve [eapply seqn_disj_ra; tac_a];
    try solve [eapply seqn_disj_rb; tac_a]
  | |- seqn _ _ _ _ (f_imp ?AA ?BB) =>
    try solve [eapply seqn_imp_r; tac_a]
  | |- seqn _ _ _ _ (f_box ?AA) =>
    try solve [eapply seqn_box_r; tac_a]
  | |- seqn _ _ _ _ (f_dia ?AA) =>
    try solve [eapply seqn_dia_ra; tac_a];
    try solve [
      match goal with
      | |- seqn _ ?ff _ _ _ =>
          try solve [rewrite_list ff [1,0,1] tac5]
      end]

  | |- seqn ?nn ?ff ?gg ?ll ?CC =>
    try solve [rewrite_list ll [1,0,1] tac1];
    try solve [rewrite_list gg [1,0,1] tac2];
    try solve [rewrite_list ff [1,0,1] tac3];
    try solve [rewrite_list gg [1,0,1] tac4]
  | _ => idtac
  end.


(** depends on rewrite_list,
   trys l1 constructors,
   no try solve, which means this tac return premises as new goals *)
Ltac try_seqn_l1 :=
let tac1 := 
  first [
    eapply seqn_id1|
    eapply seqn_bot1|
    eapply seqn_conj_l1|
    eapply seqn_disj_l1|
    eapply seqn_imp_l1|
    eapply seqn_box_l1|
    eapply seqn_dia_l1] in

  match goal with
  | |- seqn ?nn ?ff ?gg ?ll ?CC =>
    rewrite_list_wts ll [1,0,1] tac1
  end.

Ltac try_seqn_l2 :=
let tac2 :=
  first [
    eapply seqn_id2|
    eapply seqn_bot2|
    eapply seqn_conj_l2|
    eapply seqn_disj_l2a|
    eapply seqn_imp_l2a|
    eapply seqn_box_l2|
    eapply seqn_dia_l2] in

  match goal with
  | |- seqn ?nn ?ff ?gg ?ll ?CC =>
    rewrite_list_wts gg [1,0,1] tac2
  end.

Ltac try_seqn_l3 :=
let tac33 :=
  first [ 
    eapply seqn_bot3|
    eapply seqn_conj_l3|
    eapply seqn_disj_l3|
    eapply seqn_imp_l3|
    eapply seqn_box_l3|
    eapply seqn_dia_l3] in

let tac3 :=
  (idtac; match goal with
  | |- seqn _ (_++?pp::_) _ _ _ => 
      rewrite_list_wts pp [1,0,1] tac33
  end; idtac)
in

  match goal with
  | |- seqn ?nn ?ff ?gg ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac3
  end.

Ltac try_seqn_r :=
  match goal with
  | |- seqn _ _ _ _ (f_conj ?AA ?BB) =>
    eapply seqn_conj_r
  | |- seqn _ _ _ _ (f_disj ?AA ?BB) =>
    eapply seqn_disj_ra
  | |- seqn _ _ _ _ (f_imp ?AA ?BB) =>
    eapply seqn_imp_r
  | |- seqn _ _ _ _ (f_box ?AA) =>
    eapply seqn_box_r
  | |- seqn _ _ _ _ (f_dia ?AA) =>
    eapply seqn_dia_ra
  end.

Ltac try_seqn_b :=

let tac44 :=
  first [
    eapply seqn_disj_l2b|
    eapply seqn_imp_l2b] in

let tac4 :=
  (match goal with
  | |- seqn _ ?ff (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac44
  | |- seqn _ ?ff (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac44
  end; idtac)
in

let tac5 :=
  (eapply seqn_dia_rb)
in

  match goal with
  | |- seqn _ _ _ _ (f_disj ?AA ?BB) =>
    eapply seqn_disj_rb
  | |- seqn _ ?ff _ _ (f_dia ?AA) =>
    rewrite_list_wts ff [1,0,1] tac5
  | |- seqn ?nn ?ff ?gg ?ll ?CC =>
    rewrite_list_wts gg [1,0,1] tac4
  end.

(** try_seqn doesn't try to solve the goal but apply one of infer rules of seqn.
   If there are multiple infer rules which may be applied to the goal, then it returns the
   first possible application of infer rule.
   You may use try_seqn_b to explicitly apply those infer rules which are named ...b.
   Those infer rules cannot be applied unless we call try_seqn_b. *)
Ltac try_seqn :=
  first [
    eapply seqn_top|
    try_seqn_l1|
    try_seqn_l2|
    try_seqn_l3|
    try_seqn_r].

(** The same as tryall_seqn_constr but this one applies rules from seqle definition. *)
Ltac tryall_seqle_constr tac_a tac_b :=
let tac1 := 
  solve [
    eapply seqle_id1|
    eapply seqle_bot1|
    eapply seqle_conj_l1; tac_a|
    eapply seqle_disj_l1; [tac_a|tac_b]|
    eapply seqle_imp_l1; [tac_a|tac_b]|
    eapply seqle_box_l1; tac_a |
    eapply seqle_dia_l1; tac_a] in

let tac2 :=
  solve [
    eapply seqle_id2|
    eapply seqle_bot2|
    eapply seqle_conj_l2; tac_a|
    eapply seqle_disj_l2a; [tac_a| tac_b]|
    eapply seqle_imp_l2a; [tac_a|tac_b]|
    eapply seqle_box_l2; tac_a|
    eapply seqle_dia_l2; tac_a] in

let tac33 :=
  solve [ 
    eapply seqle_bot3|
    eapply seqle_conj_l3; tac_a|
    eapply seqle_disj_l3; [tac_a|tac_b]|
    eapply seqle_imp_l3; [tac_a|tac_b]|
    eapply seqle_box_l3; tac_a|
    eapply seqle_dia_l3; tac_a] in

let tac3 :=
  (idtac; match goal with
  | |- seqle _ (_++?pp::_) _ _ _ => try solve [rewrite_list pp [1,0,1] tac33]
  end; idtac)
in

let tac44 :=
  solve [
    eapply seqle_disj_l2b; [tac_a| tac_b]|
    eapply seqle_imp_l2b; [tac_a | tac_b]] in

let tac4 :=
  (idtac; match goal with
  | |- seqle _ ?ff (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    try solve [rewrite_list ff [1,0,1] tac44]
  | |- seqle _ ?ff (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC =>
    try solve [rewrite_list ff [1,0,1] tac44]
  end; idtac)
in

let tac5 :=
  solve [eapply seqle_dia_rb; tac_a]
in

  match goal with
  | |- seqle _ _ _ _ f_top =>
    try solve [eapply seqle_top]
  | |- seqle _ _ _ _ (f_conj ?AA ?BB) =>
    try solve [eapply seqle_conj_r; [tac_a| tac_b]]
  | |- seqle _ _ _ _ (f_disj ?AA ?BB) =>
    try solve [eapply seqle_disj_ra; tac_a];
    try solve [eapply seqle_disj_rb; tac_a]
  | |- seqle _ _ _ _ (f_imp ?AA ?BB) =>
    try solve [eapply seqle_imp_r; tac_a]
  | |- seqle _ _ _ _ (f_box ?AA) =>
    try solve [eapply seqle_box_r; tac_a]
  | |- seqle _ _ _ _ (f_dia ?AA) =>
    try solve [eapply seqle_dia_ra; tac_a];
    try solve [
      match goal with
      | |- seqle _ ?ff _ _ _ =>
          try solve [rewrite_list ff [1,0,1] tac5]
      end]

  | |- seqle ?nn ?ff ?gg ?ll ?CC =>
    try solve [rewrite_list ll [1,0,1] tac1];
    try solve [rewrite_list gg [1,0,1] tac2];
    try solve [rewrite_list ff [1,0,1] tac3];
    try solve [rewrite_list gg [1,0,1] tac4]
  | _ => idtac
  end.


(** depends on rewrite_list,
   trys l1 constructors,
   no try solve, which means this tac return premises as new goals *)
Ltac try_seqle_l1 :=
let tac1 := 
  first [
    eapply seqle_id1|
    eapply seqle_bot1|
    eapply seqle_conj_l1|
    eapply seqle_disj_l1|
    eapply seqle_imp_l1|
    eapply seqle_box_l1|
    eapply seqle_dia_l1] in

  match goal with
  | |- seqle ?nn ?ff ?gg ?ll ?CC =>
    rewrite_list_wts ll [1,0,1] tac1
  end.

Ltac try_seqle_l2 :=
let tac2 :=
  first [
    eapply seqle_id2|
    eapply seqle_bot2|
    eapply seqle_conj_l2|
    eapply seqle_disj_l2a|
    eapply seqle_imp_l2a|
    eapply seqle_box_l2|
    eapply seqle_dia_l2] in

  match goal with
  | |- seqle ?nn ?ff ?gg ?ll ?CC =>
    rewrite_list_wts gg [1,0,1] tac2
  end.

Ltac try_seqle_l3 :=
let tac33 :=
  first [ 
    eapply seqle_bot3|
    eapply seqle_conj_l3|
    eapply seqle_disj_l3|
    eapply seqle_imp_l3|
    eapply seqle_box_l3|
    eapply seqle_dia_l3] in

let tac3 :=
  (idtac; match goal with
  | |- seqle _ (_++?pp::_) _ _ _ => 
      rewrite_list_wts pp [1,0,1] tac33
  end; idtac)
in

  match goal with
  | |- seqle ?nn ?ff ?gg ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac3
  end.

Ltac try_seqle_r :=
  match goal with
  | |- seqle _ _ _ _ (f_conj ?AA ?BB) =>
    eapply seqle_conj_r
  | |- seqle _ _ _ _ (f_disj ?AA ?BB) =>
    eapply seqle_disj_ra
  | |- seqle _ _ _ _ (f_imp ?AA ?BB) =>
    eapply seqle_imp_r
  | |- seqle _ _ _ _ (f_box ?AA) =>
    eapply seqle_box_r
  | |- seqle _ _ _ _ (f_dia ?AA) =>
    eapply seqle_dia_ra
  end.

Ltac try_seqle_b :=

let tac44 :=
  first [
    eapply seqle_disj_l2b|
    eapply seqle_imp_l2b] in

let tac4 :=
  (match goal with
  | |- seqle _ ?ff (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac44
  | |- seqle _ ?ff (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac44
  end; idtac)
in

let tac5 :=
  (eapply seqle_dia_rb)
in

  match goal with
  | |- seqle _ _ _ _ (f_disj ?AA ?BB) =>
    eapply seqle_disj_rb
  | |- seqle _ ?ff _ _ (f_dia ?AA) =>
    rewrite_list_wts ff [1,0,1] tac5
  | |- seqle ?nn ?ff ?gg ?ll ?CC =>
    rewrite_list_wts gg [1,0,1] tac4
  end.

(*try seqle constructors except for seqle_ ... b type *)
Ltac try_seqle :=
  first [
    eapply seqle_top|
    try_seqle_l1|
    try_seqle_l2|
    try_seqle_l3|
    try_seqle_r].

  
Theorem plus_one_le_exists:
  forall (a b c:nat), a + b + 1 <= c ->
    exists a', exists b', a <= a' /\ b <= b' /\ c = a'+b'+1.
Proof.
  intros.
  exists a.
  exists (c-a-1).
  repeat split; omega.
Qed.

(** we have equivalence relation between three defintions (seq, seqn, seqle) *)  
Theorem seqn_seqle:
  forall (n:nat) (f:frame) (g l:context) (C:formula),
    seqn n f g l C -> forall (m:nat), n<=m -> seqle m f g l C.
Proof.
  intros n f g l C H.

  let tac_b := 
    try solve [eapply seqle_disj_l2b; eauto with arith];
    try solve [eapply seqle_disj_rb; eauto with arith];
    try solve [eapply seqle_imp_l2b; eauto with arith];
    try solve [eapply seqle_dia_rb; eauto with arith]
  in

  induction H; eauto;
  try solve [
    destruct m;
    [intros Hm; contradict Hm; omega|
     intros;
     replace (S m) with (m+1); [|omega];
     constructor; eapply IHseqn; omega]];
  try solve [
    intros m Hm;
    eapply plus_one_le_exists in Hm;
    destruct Hm as [a [b Hm]]; destruct_conjs; subst;
    try solve [constructor; eauto with arith];
    try tac_b].

  destruct m;
  [intros Hm; contradict Hm; omega|
   intros;
   replace (S m) with (m+1); [|omega];
   eapply seqle_disj_rb; eapply IHseqn; omega].
  
  destruct m;
  [intros Hm; contradict Hm; omega|
   intros;
   replace (S m) with (m+1); [|omega];
   eapply seqle_dia_rb; eapply IHseqn; omega].
Qed.

Theorem seqle_seqn:
  forall (n:nat),
    (forall (f:frame) (g l:context) (C:formula),
    seqle n f g l C -> exists m, m<=n /\ seqn m f g l C) /\
    True.
Proof.
  eapply complete_nat_ind.
  split; intros; auto.
  
  inversion H; subst;
  exists 0; intros; eauto;
  contradict_plus_eq_O.

  intros; split; intros; auto.
  
  inversion H0; subst;
  try solve [exists 0; intros; auto with arith];
  try solve [
  let tac:=
    eauto
  in
  match goal with
  | H: forall m, m < ?n0+1 -> _ /\ True, H1:seqle ?n0 ?f ?g ?l ?C |- _ =>
    assert (n0 < n0+1) as Hn0; [omega|];
    pose proof (H n0 Hn0) as IH1;
    destruct IH1 as [IH1 IH2]; clear Hn0 IH2;
    destruct (IH1 f g l C H1) as [m0 [IHm IH]];
    exists (m0+1); split; [omega|tryall_seqn_constr tac tac]
  end];
  try solve [
  let tac:=
    eauto
  in
  match goal with
  | H: forall m, m<?n1+?n2+1 -> _ /\ True, H1:seqle ?n1 ?f1 ?g1 ?l1 ?C1, H2:seqle ?n2 ?f2 ?g2 ?l2 ?C2 |- _ =>
    assert (n1<n1+n2+1) as Hn1; [omega|];
    assert (n2<n1+n2+1) as Hn2; [omega|];
    pose proof (H n1 Hn1) as IH1;
    pose proof (H n2 Hn2) as IH2;
    destruct IH1 as [IH1 Htrue]; clear Htrue;
    destruct IH2 as [IH2 Htrue]; clear Htrue;
    destruct (IH1 f1 g1 l1 C1 H1) as [m1 [Hm1 IHm1]];
    destruct (IH2 f2 g2 l2 C2 H2) as [m2 [Hm2 IHm2]];
    exists (m1+m2+1); split; [omega|tryall_seqn_constr tac tac]
  end].
Qed.

Ltac tryall_seq_constr tac_a tac_b :=
let tac1 := 
  solve [
    eapply seq_id1|
    eapply seq_bot1|
    eapply seq_conj_l1; tac_a|
    eapply seq_disj_l1; [tac_a|tac_b]|
    eapply seq_imp_l1; [tac_a|tac_b]|
    eapply seq_box_l1; tac_a |
    eapply seq_dia_l1; tac_a] in

let tac2 :=
  solve [
    eapply seq_id2|
    eapply seq_bot2|
    eapply seq_conj_l2; tac_a|
    eapply seq_disj_l2a; [tac_a| tac_b]|
    eapply seq_imp_l2a; [tac_a|tac_b]|
    eapply seq_box_l2; tac_a|
    eapply seq_dia_l2; tac_a] in

let tac33 :=
  solve [ 
    eapply seq_bot3|
    eapply seq_conj_l3; tac_a|
    eapply seq_disj_l3; [tac_a|tac_b]|
    eapply seq_imp_l3; [tac_a|tac_b]|
    eapply seq_box_l3; tac_a|
    eapply seq_dia_l3; tac_a] in

let tac3 :=
  (idtac; match goal with
  | |- seq (_++?pp::_) _ _ _ => try solve [rewrite_list pp [1,0,1] tac33]
  end; idtac)
in

let tac44 :=
  solve [
    eapply seq_disj_l2b; [tac_a| tac_b]|
    eapply seq_imp_l2b; [tac_a | tac_b]] in

let tac4 :=
  (idtac; match goal with
  | |- seq ?ff (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    try solve [rewrite_list ff [1,0,1] tac44]
  | |- seq ?ff (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC =>
    try solve [rewrite_list ff [1,0,1] tac44]
  end; idtac)
in

let tac5 :=
  solve [eapply seq_dia_rb; tac_a]
in

  match goal with
  | |- seq _ _ _ f_top =>
    try solve [eapply seq_top]
  | |- seq _ _ _ (f_conj ?AA ?BB) =>
    try solve [eapply seq_conj_r; [tac_a| tac_b]]
  | |- seq _ _ _ (f_disj ?AA ?BB) =>
    try solve [eapply seq_disj_ra; tac_a];
    try solve [eapply seq_disj_rb; tac_a]
  | |- seq _ _ _ (f_imp ?AA ?BB) =>
    try solve [eapply seq_imp_r; tac_a]
  | |- seq _ _ _ (f_box ?AA) =>
    try solve [eapply seq_box_r; tac_a]
  | |- seq _ _ _ (f_dia ?AA) =>
    try solve [eapply seq_dia_ra; tac_a];
    try solve [
      match goal with
      | |- seq ?ff _ _ _ =>
          try solve [rewrite_list ff [1,0,1] tac5]
      end]

  | |- seq ?ff ?gg ?ll ?CC =>
    try solve [rewrite_list ll [1,0,1] tac1];
    try solve [rewrite_list gg [1,0,1] tac2];
    try solve [rewrite_list ff [1,0,1] tac3];
    try solve [rewrite_list gg [1,0,1] tac4]
  | _ => idtac
  end.


(** depends on rewrite_list,
   trys l1 constructors,
   no try solve, which means this tac return premises as new goals *)
Ltac try_seq_l1 :=
let tac1 := 
  first [
    eapply seq_id1|
    eapply seq_bot1|
    eapply seq_conj_l1|
    eapply seq_disj_l1|
    eapply seq_imp_l1|
    eapply seq_box_l1|
    eapply seq_dia_l1] in

  match goal with
  | |- seq ?ff ?gg ?ll ?CC =>
    rewrite_list_wts ll [1,0,1] tac1
  end.

Ltac try_seq_l2 :=
let tac2 :=
  first [
    eapply seq_id2|
    eapply seq_bot2|
    eapply seq_conj_l2|
    eapply seq_disj_l2a|
    eapply seq_imp_l2a|
    eapply seq_box_l2|
    eapply seq_dia_l2] in

  match goal with
  | |- seq ?ff ?gg ?ll ?CC =>
    rewrite_list_wts gg [1,0,1] tac2
  end.

Ltac try_seq_l3 :=
let tac33 :=
  first [ 
    eapply seq_bot3|
    eapply seq_conj_l3|
    eapply seq_disj_l3|
    eapply seq_imp_l3|
    eapply seq_box_l3|
    eapply seq_dia_l3] in

let tac3 :=
  (idtac; match goal with
  | |- seq (_++?pp::_) _ _ _ => 
      rewrite_list_wts pp [1,0,1] tac33
  end; idtac)
in

  match goal with
  | |- seq ?ff ?gg ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac3
  end.

Ltac try_seq_r :=
  match goal with
  | |- seq _ _ _ (f_conj ?AA ?BB) =>
    eapply seq_conj_r
  | |- seq _ _ _ (f_disj ?AA ?BB) =>
    eapply seq_disj_ra
  | |- seq _ _ _ (f_imp ?AA ?BB) =>
    eapply seq_imp_r
  | |- seq _ _ _ (f_box ?AA) =>
    eapply seq_box_r
  | |- seq _ _ _ (f_dia ?AA) =>
    eapply seq_dia_ra
  end.

Ltac try_seq_b :=

let tac44 :=
  first [
    eapply seq_disj_l2b|
    eapply seq_imp_l2b] in

let tac4 :=
  (match goal with
  | |- seq ?ff (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac44
  | |- seq ?ff (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC =>
    rewrite_list_wts ff [1,0,1] tac44
  end; idtac)
in

let tac5 :=
  (eapply seq_dia_rb)
in

  match goal with
  | |- seq _ _ _ (f_disj ?AA ?BB) =>
    eapply seq_disj_rb
  | |- seq ?ff _ _ (f_dia ?AA) =>
    rewrite_list_wts ff [1,0,1] tac5
  | |- seq ?ff ?gg ?ll ?CC =>
    rewrite_list_wts gg [1,0,1] tac4
  end.

(*try seq constructors except for seq_ ... b type *)
Ltac try_seq :=
  first [
    eapply seq_top|
    try_seq_l1|
    try_seq_l2|
    try_seq_l3|
    try_seq_r].



Theorem seqle_le:
  forall (n m:nat) (f:frame) (g l:context) (C:formula),
    n <= m -> seqle n f g l C -> seqle m f g l C.
Proof.
  intros.
  eapply seqle_seqn in H0.
  destruct_conjs.
  eapply seqn_seqle.
  apply H2.
  omega.
Qed.

