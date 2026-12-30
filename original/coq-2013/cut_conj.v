Require Import exchange.
Require Import inversion.
Require Import patterns.

(** cut_conj.v
  - Author : Hyungchul Park
    
  see cut_top.v and cut_disj.v
*)


Theorem cut_conj :
  forall (A1 A2:formula),
    (forall n m : nat,
         (forall (f : frame) (g l : context) (C : formula),
          seqle n f g l A1 -> seqle m f g (A1 :: l) C -> seq f g l C) /\
         (forall (f : frame) (g l : context) (C : formula),
          seqle n (l :: f) g [] A1 -> seqle m f (A1 :: g) l C 
          -> seq f g l C) /\
         (forall (f : frame) (g l p : context) (C : formula),
          seqle n (l :: f) g p A1 ->
          seqle m ((A1 :: p) :: f) g l C -> seq (p :: f) g l C)) ->
    (forall n m : nat,
         (forall (f : frame) (g l : context) (C : formula),
          seqle n f g l A2 -> seqle m f g (A2 :: l) C -> seq f g l C) /\
         (forall (f : frame) (g l : context) (C : formula),
          seqle n (l :: f) g [] A2 -> seqle m f (A2 :: g) l C 
          -> seq f g l C) /\
         (forall (f : frame) (g l p : context) (C : formula),
          seqle n (l :: f) g p A2 ->
          seqle m ((A2 :: p) :: f) g l C -> seq (p :: f) g l C)) ->
   (forall n m : nat,
   (forall (f : frame) (g l : context) (C : formula),
    seqle n f g l (f_conj A1 A2) ->
    seqle m f g (f_conj A1 A2 :: l) C -> seq f g l C) /\
   (forall (f : frame) (g l : context) (C : formula),
    seqle n (l :: f) g [] (f_conj A1 A2) ->
    seqle m f (f_conj A1 A2 :: g) l C -> seq f g l C) /\
   (forall (f : frame) (g l p : context) (C : formula),
    seqle n (l :: f) g p (f_conj A1 A2) ->
    seqle m ((f_conj A1 A2 :: p) :: f) g l C -> seq (p :: f) g l C)).
Proof.

intros A1 A2 IHA1 IHA2.

intros n m.
generalize dependent n.
induction m.

SCase "n=0".
intro n.
repeat split; intros.

SSCase "cut1".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

SSCase "cut2".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

SSCase "cut3".
inversion H0; subst;
contradict_plus_eq_O;
repeat list_eq_mismatch_analysis;
try try_seq.

SCase "n=S n".

destruct_cut_IH.

intro n.
repeat split; intros.

SSCase "cut1".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall1 IH1 IH2 IH3].

assert (seq f g (B::l2) C).
destruct (IHA1 n m) as [IHAA1 [IHAA2 IHAA3]].
eapply IHAA1.
eapply inversion_seqle_conj_ra with (A:=A) (B:=B).
apply_structural H.
apply_seqle_le.

apply_seq_seqle H2.

destruct (IHA2 n x) as [IHBB1 [IHBB2 IHBB3]].
eapply IHBB1.
eapply inversion_seqle_conj_rb with (A:=A).
apply_structural H.
apply_seqle_le_struct H.

SSCase "cut2".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall1 IH1 IH2 IH3].

assert (seq f (B::g2) l C).
destruct (IHA1 n m) as [IHAA1 [IHAA2 IHAA3]].
eapply IHAA2.
eapply inversion_seqle_conj_ra with (A:=A) (B:=B).
apply_structural H.
apply_seqle_le.

apply_seq_seqle H2.

destruct (IHA2 n x) as [IHBB1 [IHBB2 IHBB3]].
eapply IHBB2.
eapply inversion_seqle_conj_rb with (A:=A).
apply_structural H.
apply_seqle_le_struct H.

SSCase "cut3".
inversion H0; subst;
repeat list_eq_mismatch_analysis;
try solve [try_seq];
try solve [apply_IHall1 IH1 IH2 IH3].

destruct (IHA1 n m) as [IHAA1 [IHAA2 IHAA3]].
assert (seq ((B::p2)::f2) g l C).
eapply IHAA3.
eapply inversion_seqle_conj_ra with (B:=B).
apply_structural H.
apply_seqle_le.
apply_seq_seqle H2.

destruct (IHA2 n x) as [IHBB1 [IHBB2 IHBB3]].
eapply IHBB3.
eapply inversion_seqle_conj_rb with (A:=A).
apply_seqle_le.
apply_seqle_le_struct H2.

try_seq.
norm_list.
eapply exchange_seq_p_pred.
eapply IH3.
eapply exchange_seqle_p_pred.
eapply inversion_seqle_dia_l1.
apply_structural H.
apply_seqle_le_struct H3.

Qed.
