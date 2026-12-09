(** * Peeling a bipartite relation without small 2-core

Let [e] be a relation between two finite types [X] and [Y] without 2-core [(P0, R0)] with
[R0] of size at most [M] (every element of the nonempty set [P0] has two neighbours in [R0] and
conversely).  If every element of a nonempty set [P] has two neighbours in a set [R] of size at
most [M], then [P] is smaller than [R].

Proof by induction on [|R|].  As [(P, R)] is not a 2-core, some [r] in [R] has at most one
neighbour in [P].  Removing [r] from [R], the elements of [P] that keep two neighbours form a set
[P'] with [|P| <= |P'| + 1], and either [P'] is empty ([|P| <= 1 < 2 <= |R|]) or the induction
hypothesis gives [|P'| < |R| - 1]. *)

From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Peel.
Variables (X Y : finType) (e : X -> Y -> bool) (M : nat).

Hypothesis no_core : forall (P0 : {set X}) (R0 : {set Y}),
  P0 != set0 -> #|R0| <= M ->
  {in P0, forall p, 1 < #|[set q in R0 | e p q]|} ->
  {in R0, forall r, 1 < #|[set q in P0 | e q r]|} -> False.

Lemma peel (P : {set X}) (R : {set Y}) :
  P != set0 -> #|R| <= M -> {in P, forall p, 1 < #|[set q in R | e p q]|} -> #|P| < #|R|.
Proof.
have [k] := ubnP #|R|; elim: k P R => // k IH P R; rewrite ltnS => le_Rk P0 le_RM hP.
have [hR|] := boolP [forall r in R, 1 < #|[set q in P | e q r]|].
  by case: (no_core P0 le_RM hP (forall_inP hR)).
rewrite negb_forall_in => /exists_inP[r rR]; rewrite -leqNgt => le_r1.
pose R' := R :\ r; pose P' := [set p in P | 1 < #|[set q in R' | e p q]|].
have cardR : #|R| = #|R'|.+1 by rewrite (cardsD1 r R) rR.
have le_PP' : #|P| <= #|P'|.+1.
  have sP' : P' \subset P by apply/subsetP => p; rewrite inE => /andP[].
  rewrite -(cardsID P' P) (setIidPr sP') -add1n addnC leq_add2r (leq_trans _ le_r1) //.
  apply/subset_leq_card/subsetP => p; rewrite !inE => /andP[pP' pP]; rewrite pP /=.
  apply: contraR pP' => epr; rewrite pP /=; apply: leq_trans (hP p pP) _.
  apply/subset_leq_card/subsetP => q; rewrite !inE => /andP[qR epq].
  by rewrite qR epq !andbT; apply: contraNneq epr => <-.
have [P'0|P'n0] := eqVneq P' set0.
  have [p pP] := set0Pn _ P0; move: le_PP'; rewrite P'0 cards0 => le_P1.
  have sR : [set q in R | e p q] \subset R by apply/subsetP => q; rewrite inE => /andP[].
  exact: leq_ltn_trans le_P1 (leq_trans (hP p pP) (subset_leq_card sR)).
have hP' : {in P', forall p, 1 < #|[set q in R' | e p q]|} by move=> p; rewrite inE => /andP[].
rewrite cardR in le_Rk le_RM *.
by rewrite ltnS (leq_trans le_PP' (IH _ _ le_Rk P'n0 (ltnW le_RM) hP')).
Qed.

End Peel.
