Require Export structural.
Require Export properties.
Require Import contraction.

(** patterns.v
  - Author : Hyungchul Park

  inversion_and_apply ltac solve goals which require application of inversion 
  properties prior to apply_structural. A number of patterns look messy. But,
  this pattern matching is nothing but enumeration of possible cases. I tried to
  automate this part and found that automation using ltac code was very slow.
  Rather, enumerating all the cases with pattern is much faster and easier to
  debug.
  Applications of inversion_and_apply are found in cut_*.v files.
*)

Ltac inversion_and_apply :=
  match goal with
  | H:seqle _ ?ff ?gg ?ll ?CC |-
    seqle _ ?ff ?gg ?ll ?CC =>
    apply H
  | H:seqle _ ?ff ?gg (?ll1++f_conj ?AA ?BB::?ll2) ?CC |-
    seqle _ ?ff ?gg (?ll1++?AA::?BB::?ll2) ?CC =>
    eapply inversion_seqle_conj_l1_mid;
    apply H
  | H:seqle _ ?ff (?gg1++f_conj ?AA ?BB::?gg2) ?ll ?CC |-
    seqle _ ?ff (?gg1++?AA::?BB::?gg2) ?ll ?CC =>
    eapply inversion_seqle_conj_l2_mid;
    apply H
  | H:seqle _ (?ff1++(?pp1++f_conj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?ff1++(?pp1++?AA::?BB::?pp2)::?ff2) ?gg ?ll ?CC =>
    eapply inversion_seqle_conj_l3_mid_mid;
    apply H
  | H:seqle _ ?ff ?gg ?ll (f_conj ?AA ?BB) |-
    seqle _ ?ff ?gg ?ll ?AA =>
    eapply inversion_seqle_conj_ra;
    apply H
  | H:seqle _ ?ff ?gg ?ll (f_conj ?AA ?BB) |-
    seqle _ ?ff ?gg ?ll ?BB =>
    eapply inversion_seqle_conj_rb;
    apply H
  | H:seqle _ ?ff ?gg (?ll1++f_disj ?AA ?BB::?ll2) ?CC |-
    seqle _ ?ff ?gg (?ll1++?AA::?ll2) ?CC =>
    eapply inversion_seqle_disj_l1a_mid with (B:=BB);
    apply H
  | H:seqle _ ?ff ?gg (?ll1++f_disj ?AA ?BB::?ll2) ?CC |-
    seqle _ ?ff ?gg (?ll1++?BB::?ll2) ?CC =>
    eapply inversion_seqle_disj_l1b_mid with (A:=AA);
    apply H
  | H:seqle _ (?ff1++(?pp1++f_disj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?ff1++(?pp1++?AA::?pp2)::?ff2) ?gg ?ll ?CC =>
    eapply inversion_seqle_disj_l3a_mid_mid with (B:=BB);
    apply H
  | H:seqle _ (?ff1++(?pp1++f_disj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?ff1++(?pp1++?BB::?pp2)::?ff2) ?gg ?ll ?CC =>
    eapply inversion_seqle_disj_l3b_mid_mid with (A:=AA);
    apply H
  | H:seqle _ ?ff ?gg (?ll1++f_imp ?AA ?BB::?ll2) ?CC |-
    seqle _ ?ff ?gg (?ll1++?BB::?ll2) ?CC =>
    eapply weakening_imp_seqle_l1_mid with (A:=AA);
    apply H
  | H:seqle _ (?ff1++(?ll1++f_imp ?AA ?BB::?ll2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?ff1++(?ll1++?BB::?ll2)::?ff2) ?gg ?ll ?CC =>
    eapply weakening_imp_seqle_l3_mid_mid with (A:=AA);
    apply H
  | H:seqle _ _ _ (?ll1++f_box ?AA::?ll2) ?CC |-
    seqle _ _ (?AA::_) (?ll1++?ll2) ?CC =>
    eapply inversion_seqle_box_l1_mid;
    apply H
  | H:seqle _ _ (?gg1++f_box ?AA::?gg2) _ ?CC |-
    seqle _ _ (?AA::?gg1++?gg2) _ ?CC =>
    eapply inversion_seqle_box_l2_mid;
    apply H
  | H:seqle _ (?ff1++(?pp1++f_box ?AA::?pp2)::?ff2) ?gg _ ?CC |-
    seqle _ (?ff1++(?pp1++?pp2)::?ff2) (?AA::?gg) _ ?CC =>
    eapply inversion_seqle_box_l3_mid;
    apply H
  | H:seqle _ ?ff _ (?ll1++f_dia ?AA::?ll2) ?CC |-
    seqle _ ([?AA]::?ff) _ (?ll1++?ll2) ?CC =>
    eapply inversion_seqle_dia_l1_mid;
    apply H
  | H:seqle _ ?ff (?gg1++f_dia ?AA::?gg2) _ ?CC |-
    seqle _ ([?AA]::?ff) (?gg1++?gg2) _ ?CC =>
    eapply inversion_seqle_dia_l2_mid;
    apply H
  | H:seqle _ (?ff1++(?pp1++f_dia ?AA::?pp2)::?ff2) ?gg _ ?CC |-
    seqle _ ([?AA]::?ff1++(?pp1++?pp2)::?ff2) ?gg _ ?CC =>
    eapply inversion_seqle_dia_l3_mid;
    apply H

  | H:seqle _ ?ff ?gg (?DD::?ll1++f_conj ?AA ?BB::?ll2) ?CC |-
    seqle _ ?ff ?gg (?DD::?ll1++?AA::?BB::?ll2) ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_conj_l1_mid; norm_list;
    apply H
  | H:seqle _ ?ff ?gg (?DD::?ll1++f_disj ?AA ?BB::?ll2) ?CC |-
    seqle _ ?ff ?gg (?DD::?ll1++?AA::?ll2) ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_disj_l1a_mid with (B:=BB);
    apply H
  | H:seqle _ ?ff ?gg (?DD::?ll1++f_disj ?AA ?BB::?ll2) ?CC |-
    seqle _ ?ff ?gg (?DD::?ll1++?BB::?ll2) ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_disj_l1b_mid with (A:=AA);
    apply H
  | H:seqle _ ?ff ?gg (?DD::?ll1++f_imp ?AA ?BB::?ll2) ?CC |-
    seqle _ ?ff ?gg (?DD::?ll1++?BB::?ll2) ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply weakening_imp_seqle_l1_mid with (A:=AA); norm_list;
    apply H
  | H:seqle _ _ _ (?DD::?ll1++f_box ?AA::?ll2) ?CC |-
    seqle _ _ (?AA::_) (?DD::?ll1++?ll2) ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_box_l1_mid; norm_list;
    apply H
  | H:seqle _ ?ff _ (?DD::?ll1++f_dia ?AA::?ll2) ?CC |-
    seqle _ ([?AA]::?ff) _ (?DD::?ll1++?ll2) ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_dia_l1_mid; norm_list;
    apply H

  | H:seqle _ ?ff (?DD::?gg1++f_conj ?AA ?BB::?gg2) ?ll ?CC |-
    seqle _ ?ff (?DD::?gg1++?AA::?BB::?gg2) ?ll ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_conj_l2_mid; norm_list;
    apply H
  | H:seqle _ ?ff (?DD::?gg1++f_box ?AA::?gg2) ?ll ?CC |-
    seqle _ ?ff (?DD::?AA::?gg1++?gg2) ?ll ?CC =>
    eapply exchange_seqle_l2_pred; rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_box_l2_mid; norm_list;
    apply H
  | H:seqle _ _ (?DD::?gg) (?ll1++f_box ?AA::?ll2) ?CC |-
    seqle _ _ (?DD::?AA::?gg) (?ll1++?ll2) ?CC =>
    eapply exchange_seqle_l2_pred;
    eapply inversion_seqle_box_l1_mid;
    apply H
  | H:seqle _ (?ff1++(?pp1++f_box ?AA::?pp2)::?ff2) (?DD::?gg) _ ?CC |-
    seqle _ (?ff1++(?pp1++?pp2)::?ff2) (?DD::?AA::?gg) _ ?CC =>
    eapply exchange_seqle_l2_pred;
    eapply inversion_seqle_box_l3_mid;
    apply H
  | H:seqle _ ?ff (?DD::?gg1++f_dia ?AA::?gg2) _ ?CC |-
    seqle _ ([?AA]::?ff) (?DD::?gg1++?gg2) _ ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_dia_l2_mid; norm_list;
    apply H
  | H:seqle _ ((?DD::?ll1++f_imp ?AA ?BB::?ll2)::?ff2) ?gg ?ll ?CC |-
    seqle _ ((?DD::?ll1++?BB::?ll2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply weakening_imp_seqle_l3_mid with (A:=AA); norm_list;
    apply H
  | H:seqle _ ((?DD::?pp1++f_box ?AA::?pp2)::?ff2) ?gg _ ?CC |-
    seqle _ ((?DD::?pp1++?pp2)::?ff2) (?AA::?gg) _ ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_box_l3; norm_list;
    apply_structural H

  | H:seqle _ ((?pp1++f_conj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ ((?pp1++?AA::?BB::?pp2)::?ff2) ?gg ?ll ?CC =>
    eapply inversion_seqle_conj_l3_mid;
    apply H
  | H:seqle _ ((?DD::?pp1++f_conj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ ((?DD::?pp1++?AA::?BB::?pp2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_conj_l3_mid; norm_list;
    apply H
  | H:seqle _ (?pp3::?ff1++(?pp1++f_conj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?pp3::?ff1++(?pp1++?AA::?BB::?pp2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=pp3);
    eapply inversion_seqle_conj_l3_mid_mid; norm_list;
    apply H
  | H:seqle _ ((?pp1++f_disj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ ((?pp1++?AA::?pp2)::?ff2) ?gg ?ll ?CC =>
    eapply inversion_seqle_disj_l3a_mid with (B:=BB);
    apply H
  | H:seqle _ ((?pp1++f_disj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ ((?pp1++?BB::?pp2)::?ff2) ?gg ?ll ?CC =>
    eapply inversion_seqle_disj_l3b_mid with (A:=AA);
    apply H
  | H:seqle _ ((?DD::?pp1++f_disj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ ((?DD::?pp1++?AA::?pp2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_disj_l3a_mid with (B:=BB); norm_list;
    apply H
  | H:seqle _ ((?DD::?pp1++f_disj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ ((?DD::?pp1++?BB::?pp2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=DD);
    eapply inversion_seqle_disj_l3b_mid with (A:=AA); norm_list;
    apply H
  | H:seqle _ (?pp::?ff) (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC |-
    seqle _ ((?AA::?pp)::?ff) (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    eapply inversion_seqle_disj_l3a with (B:=BB);
    apply_structural H
  | H:seqle _ (?pp::?ff) (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC |-
    seqle _ ((?BB::?pp)::?ff) (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    eapply inversion_seqle_disj_l3b with (A:=AA);
    apply_structural H
  | H:seqle _ (?pp1::?ff1++?pp::?ff2) (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC |-
    seqle _ (?pp1::?ff1++(?AA::?pp)::?ff2) (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    rewrite app_comm_cons with (a:=pp1);
    eapply exchange_seqle_p_to_mid;
    eapply inversion_seqle_disj_l3a with (B:=BB);
    apply_structural H
  | H:seqle _ (?pp1::?ff1++?pp::?ff) (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC |-
    seqle _ (?pp1::?ff1++(?BB::?pp)::?ff) (?gg1++f_disj ?AA ?BB::?gg2) ?ll ?CC =>
    rewrite app_comm_cons with (a:=pp1);
    eapply exchange_seqle_p_to_mid;
    eapply inversion_seqle_disj_l3b with (A:=AA);
    apply_structural H
  | H:seqle _ (?pp3::?ff1++(?pp1++f_disj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?pp3::?ff1++(?pp1++?AA::?pp2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=pp3);
    eapply inversion_seqle_disj_l3a_mid_mid with (B:=BB);
    apply H
  | H:seqle _ (?pp3::?ff1++(?pp1++f_disj ?AA ?BB::?pp2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?pp3::?ff1++(?pp1++?BB::?pp2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=pp3);
    eapply inversion_seqle_disj_l3b_mid_mid with (A:=AA);
    apply H
  | H:seqle _ ((?ll1++f_imp ?AA ?BB::?ll2)::?ff2) ?gg ?ll ?CC |-
    seqle _ ((?ll1++?BB::?ll2)::?ff2) ?gg ?ll ?CC =>
    eapply weakening_imp_seqle_l3_mid with (A:=AA);
    apply H
  | H:seqle _ (?pp::?ff) (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC |-
    seqle _ ((?BB::?pp)::?ff) (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC =>
    eapply weakening_imp_seqle_l3 with (A:=AA);
    apply_structural H
  | H:seqle _ (?pp::?ff1++(f_imp ?AA ?BB::?ll2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?pp::?ff1++(?BB::?ll2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=pp);
    eapply exchange_seqle_p_to_mid;
    eapply weakening_imp_seqle_l3 with (A:=AA);
    apply_structural H
  | H:seqle _ (?pp::?ff1++(?ll1++f_imp ?AA ?BB::?ll2)::?ff2) ?gg ?ll ?CC |-
    seqle _ (?pp::?ff1++(?ll1++?BB::?ll2)::?ff2) ?gg ?ll ?CC =>
    rewrite app_comm_cons with (a:=pp);
    eapply weakening_imp_seqle_l3_mid_mid with (A:=AA); norm_list;
    apply_structural H
  | H:seqle _ ((?pp1++f_box ?AA::?pp2)::?ff2) ?gg _ ?CC |-
    seqle _ ((?pp1++?pp2)::?ff2) (?AA::?gg) _ ?CC =>
    eapply inversion_seqle_box_l3;
    apply_structural H
  | H:seqle _ (?pp::?ff1++(?pp1++f_box ?AA::?pp2)::?ff2) ?gg _ ?CC |-
    seqle _ (?pp::?ff1++(?pp1++?pp2)::?ff2) (?AA::?gg) _ ?CC =>
    rewrite app_comm_cons with (a:=pp);
    eapply inversion_seqle_box_l3_mid; norm_list;
    apply H
  | H:seqle _ ((?pp1++f_dia ?AA::?pp2)::?ff2) ?gg _ ?CC |-
    seqle _ ((?pp1++?pp2)::[?AA]::?ff2) ?gg _ ?CC =>
    eapply exchange_seqle_p_pred;
    eapply inversion_seqle_dia_l3;
    apply_structural H
  | H: seqle _ (?pp::?ff) (?gg1++f_dia ?AA::?gg2) _ ?CC |-
    seqle _ (?pp::[?AA]::?ff) (?gg1++?gg2) _ ?CC =>
    eapply exchange_seqle_p_pred;
    eapply inversion_seqle_dia_l2;
    apply_structural H
  | H:seqle _ (?pp::?ff1++(?pp1++f_dia ?AA::?pp2)::?ff2) ?gg _ ?CC |-
    seqle _ (?pp::[?AA]::?ff1++(?pp1++?pp2)::?ff2) ?gg _ ?CC =>
    eapply exchange_seqle_p_pred;
    rewrite app_comm_cons with (a:=pp);
    eapply inversion_seqle_dia_l3_mid;
    apply_structural H

  | H:seqle _ ?ff ?gg ?ll ?CC |-
    seqle _ ?ff ?gg (?AA::?ll) ?CC =>
    apply_structural H
  | H:seqle _ ?ff ?gg (?AA::?ll) ?CC |-
    seqle _ ?ff ?gg (?AA::?BB::?ll) ?CC =>
    apply_structural H
  | H:seqle _ (?ff1++?pp::?ff2) ?gg ?ll ?CC |-
    seqle _ (?ff1++(?AA::?pp)::?ff2) ?gg ?ll ?CC =>
    apply_structural H
  | H:seqle _ (?ff1++?pp::?ff2) ?gg ?ll ?CC |-
    seqle _ (?ff1++(?AA::?pp)::?ff2) ?gg ?ll ?CC =>
    apply_structural H
  | H:seqle _ ?ff ?gg ?ll ?CC |-
    seqle _ ([]::?ff) ?gg ?ll ?CC =>
    apply_structural H
  | H:seqle _ (?pp1::?ff1++?pp2::?ff2) ?gg ?ll ?CC |-
    seqle _ (?pp2::?ff1++?pp1::?ff2) ?gg ?ll ?CC =>
    apply_structural H
  | H:seqle _ (?pp1::?ff1++?pp2::?ff2) (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC |-
    seqle _ (?pp1::?ff1++(?BB::?pp2)::?ff2) (?gg1++f_imp ?AA ?BB::?gg2) ?ll ?CC =>
    apply_structural H
  | H:seqle _ (?pp::?ff) ?gg ?ll ?CC |-
    seqle _ ((?AA::?pp)::?ff) ?gg ?ll ?CC =>
    apply_structural H
  end.

(** To prove cut_elimination theorem, we use IH of cut_elimination.
   apply_IHall, apply_IHall1 are applied after inversion on hypothesis(seqle).
   After one of three IH is applied based on pattern matching, these ltacs 
   solve the subgoals using apply_seqle_le and inversion_and_apply.
   Those subgoals which are not covered by these ltacs must be handled manually
   in the cut_*.v files.
*)
Ltac apply_IHall IH1 IH2 IH3 :=
let tac1 :=
  match goal with
  | H1:seqle _ _ _ (?AA::_) ?CC, H2:seqle _ _ _ _ ?AA |-
    seq _ _ _ ?CC =>
    eapply IH1
  | H1:seqle _ _ _ (?BB::?AA::_) ?CC, H2:seqle _ _ _ _ ?AA |-
    seq _ _ _ ?CC =>
    eapply IH1
  end;
  [apply_seqle_le|
   inversion_and_apply]
in
let tac2 :=
  match goal with
  | H1:seqle _ _ (?AA::_) _ ?CC, H2:seqle _ _ _ _ ?AA |-
    seq _ _ _ ?CC =>
    eapply IH2
  | H1:seqle _ _ (?BB::?AA::_) _ ?CC, H2:seqle _ _ _ _ ?AA |-
    seq _ _ _ ?CC =>
    eapply exchange_seqle_l2_pred in H1;
    eapply IH2
  end;
  [apply_seqle_le|
   inversion_and_apply]
in
let tac3 := 
  match goal with
  | H1:seqle _ (_::(?AA::?pp)::_) _ _ ?CC, H2:seqle _ _ _ ?pp ?AA |-
    seq (_::?pp::_) _ _ ?CC =>
    eapply exchange_seqle_p_pred in H1;
    eapply exchange_seq_p_pred;
    eapply IH3
  | H1:seqle _ ((?BB::?AA::?pp)::_) _ _ ?CC, H2:seqle _ ((?DD::?AA::?pp)::_) _ _ ?CC,
    H3:seqle _ _ _ ?pp ?AA |- seq _ _ _ ?CC =>
    eapply exchange_seqle_l3_pred_pred in H1;
    eapply exchange_seqle_l3_pred_pred in H2;
    eapply IH3
  | H1:seqle _ ((?BB::?AA::?pp)::_) _ _ ?CC, H3:seqle _ _ _ ?pp ?AA |- seq _ _ _ ?CC =>
    eapply exchange_seqle_l3_pred_pred in H1;
    eapply IH3
  | H1:seqle _ (?ff1++(?AA::?pp)::?ff2) _ _ ?CC, H2:seqle _ _ _ ?pp ?AA |-
    seq (?ff1++?pp::?ff2) ?gg ?ll ?CC =>
      eapply exchange_seq_p_to_mid;
      eapply IH3;
      eapply exchange_seqle_p_to_begin
  | H1:seqle _ ((?AA::?pp)::_) _ _ ?CC, H2:seqle _ _ _ ?pp ?AA |-
    seq _ _ _ ?CC =>
    eapply IH3
  | H1:seqle _ ((?BB::?AA::?pp)::_) _ _ ?CC, H2:seqle _ _ _ ?pp ?AA |-
    seq _ _ _ ?CC =>
    eapply exchange_seqle_l3_pred_pred in H1;
    eapply IH3
  end;
  [apply_seqle_le|
   inversion_and_apply]
in
let tac4 :=
  idtac; match goal with
  | H:seqle ?nn ?ff ?gg ?ll ?CC |- seq ?ff ?gg ?ll ?CC =>
    eapply seqle_seq with (n:=nn); auto
  end
in
let tac :=
  norm_list;
  first [tac1|tac2|tac3|tac4]
in
tryall_seq_constr tac tac.

Ltac apply_IHall1 IH1 IH2 IH3 :=
let tac1 :=
  match goal with
  | H1:seqle _ _ _ (?AA::_) ?CC, H2:seqle _ _ _ _ ?AA |-
    seq _ _ _ ?CC =>
    eapply IH1
  | H1:seqle _ _ _ (?BB::?AA::_) ?CC, H2:seqle _ _ _ _ ?AA |-
    seq _ _ _ ?CC =>
    eapply IH1
  end;
  [inversion_and_apply|
   apply_seqle_le]
in
let tac2 :=
  match goal with
  | H1:seqle _ _ (?AA::_) _ ?CC, H2:seqle _ _ _ _ ?AA |-
    seq _ _ _ ?CC =>
    eapply IH2
  | H1:seqle _ _ (?BB::?AA::_) _ ?CC, H2:seqle _ _ _ _ ?AA |-
    seq _ _ _ ?CC =>
    eapply exchange_seqle_l2_pred in H1;
    eapply IH2
  end;
  [inversion_and_apply|
   apply_seqle_le]
in
let tac3 := 
  match goal with
  | H1:seqle _ (_::(?AA::?pp)::_) _ _ ?CC, H2:seqle _ _ _ ?pp ?AA |-
    seq (_::?pp::_) _ _ ?CC =>
    eapply exchange_seqle_p_pred in H1;
    eapply exchange_seq_p_pred;
    eapply IH3
  | H1:seqle _ ((?BB::?AA::?pp)::_) _ _ ?CC, H2:seqle _ ((?DD::?AA::?pp)::_) _ _ ?CC,
    H3:seqle _ _ _ ?pp ?AA |- seq _ _ _ ?CC =>
    eapply exchange_seqle_l3_pred_pred in H1;
    eapply exchange_seqle_l3_pred_pred in H2;
    eapply IH3
  | H1:seqle _ ((?BB::?AA::?pp)::_) _ _ ?CC, H3:seqle _ _ _ ?pp ?AA |- seq _ _ _ ?CC =>
    eapply exchange_seqle_l3_pred_pred in H1;
    eapply IH3
  | H1:seqle _ (?ff1++(?AA::?pp)::?ff2) _ _ ?CC, H2:seqle _ _ _ ?pp ?AA |-
    seq (?ff1++?pp::?ff2) ?gg ?ll ?CC =>
      eapply exchange_seq_p_to_mid;
      eapply IH3;
      eapply exchange_seqle_p_to_begin
  | H1:seqle _ ((?AA::?pp)::_) _ _ ?CC, H2:seqle _ _ _ ?pp ?AA |-
    seq _ _ _ ?CC =>
    eapply IH3
  | H1:seqle _ ((?BB::?AA::?pp)::_) _ _ ?CC, H2:seqle _ _ _ ?pp ?AA |-
    seq _ _ _ ?CC =>
    eapply exchange_seqle_l3_pred_pred in H1;
    eapply IH3
  end;
  [inversion_and_apply|
   apply_seqle_le]
in
let tac4 :=
  idtac; match goal with
  | H:seqle ?nn ?ff ?gg ?ll ?CC |- seq ?ff ?gg ?ll ?CC =>
    eapply seqle_seq with (n:=nn); auto
  end
in
let tac :=
  norm_list;
  first [tac1|tac2|tac3|tac4]
in
tryall_seq_constr tac tac.

Ltac destruct_cut_IH :=
match goal with
| IH: forall n, ?p1 /\ ?p2 /\ ?p3 |- _ =>
  assert (IH1: forall (n:nat), p1); [apply IH|];
  assert (IH2: forall (n:nat), p2); [apply IH|];
  assert (IH3: forall (n:nat), p3); [apply IH|];
  clear IH
end.
