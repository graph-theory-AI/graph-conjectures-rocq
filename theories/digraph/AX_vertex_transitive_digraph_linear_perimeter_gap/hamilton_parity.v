(** * No Hamiltonian directed cycle in the layered Cayley digraph

Assume a^2 = b^3 = (a b^2)^3 = 1 and a <> 1, so that #|gT| is even.  A Hamiltonian directed
cycle of [layered a b n] defines a permutation sigma (the successor on the cycle) with a single
orbit of even length, hence odd.  Let R be the permutation (x, i) |-> (x b, i + 1), of odd order
dividing 3k, and Psi = sigma R^-1, which maps each vertex (x, i) to itself or to (x a b^2, i).
Then Psi^3 = 1, so R and Psi are even, and so is sigma = Psi R: a contradiction.  Hence every
directed cycle has length at most (#|gT| - 1) k, and the perimeter gap is at least k. *)

From GraphTheory Require Import preliminaries digraph.
From GC.GraphLib Require Import digraph(odd_perm_odd_order).
From GC.digraph.AX_vertex_transitive_digraph_linear_perimeter_gap Require main.
From GC.digraph.AX_vertex_transitive_digraph_linear_perimeter_gap Require Import layered_cayley.
From mathcomp Require Import boot fingroup perm ssralg zmodp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.

Local Open Scope group_scope.

Section Hamiltonian.
Variables (gT : finGroupType) (a b : gT) (n : nat).
Hypotheses (aa : a * a = 1) (a1 : a != 1) (b3 : b ^+ 3 = 1) (ab3 : (a * b ^+ 2) ^+ 3 = 1).

Abbreviation D := (layered a b n).

(** The subgroup <[a]> has order 2. *)
Lemma even_group : ~~ odd #|gT|.
Proof.
have cyc_a : <[a]> = [set 1; a].
  apply/setP => y; rewrite !inE; apply/cycleP/orP => [[i ->]|[]/eqP->]; last 2 first.
  - by exists 0.
  - by exists 1%N; rewrite expg1.
  by elim: i => [|i]; [left | rewrite expgS => -[]/eqP->; rewrite ?mulg1 ?aa; [right|left]].
have := cardSg (subsetT <[a]>).
by rewrite [#|<[a]>|]/= cyc_a cards2 eq_sym a1 cardsT dvdn2.
Qed.

(** Right translations of the group gT x Z_k. *)
Definition rmul (g : gT) (d : 'Z_(n.*2.+3)) (u : D) : D := (u.1 * g, (u.2 + d)%R).

Lemma rmul_inj g d : injective (rmul g d).
Proof. by move=> [x i] [y j] /pair_equal_spec[/mulIg/= -> /addIr/= ->]. Qed.

Lemma iter_rmul g d t u : iter t (rmul g d) u = (u.1 * g ^+ t, (u.2 + d *+ t)%R).
Proof.
elim: t => [|t IH] /=; first by rewrite mulg1 addr0; case: u.
by rewrite IH /rmul /= expgSr mulgA mulrSr addrA.
Qed.

(** R maps (x, i) to (x b, i + 1). *)
Definition R := perm (@rmul_inj b 1%R).

Lemma R_even : odd_perm R = false.
Proof.
apply: (@odd_perm_odd_order _ _ (3 * n.*2.+3)); first by rewrite oddM /= odd_double.
apply/permP => u; rewrite permX (eq_iter (permE _)) iter_rmul perm1 expgM b3 expg1n mulg1.
by rewrite -mulr_natr natrM pchar_Zp // mulr0 mulr0 addr0; case: u.
Qed.

(** delta maps (x, i) to (x a b^2, i). *)
Definition delta := rmul (a * b ^+ 2) 0%R.

Lemma delta3 u : delta (delta (delta u)) = u.
Proof.
by rewrite -[LHS]/(iter 3 delta u) iter_rmul ab3 mulg1 mul0rn addr0; case: u.
Qed.

Section Cycle.
Variable c : seq D.
Hypotheses (hc : dicycle c) (size_c : size c = #|D|).

(** A Hamiltonian directed cycle [c]. *)
Let uc : uniq c := (andP (andP hc).2).2.

Let mem_c v : v \in c.
Proof. by move: v; apply/subset_cardP; rewrite ?subset_predT // -size_c (card_uniqP uc). Qed.

(** The successor on the cycle. *)
Definition sigma := perm (can_inj (prev_next uc)).

Lemma sigma_arc v : v -- sigma v.
Proof. by rewrite permE; apply: next_cycle (mem_c v); case/andP: hc => _ /andP[]. Qed.

Lemma sigma_odd : odd_perm sigma.
Proof.
have one_orbit : porbits sigma = [set porbit sigma (1, 0%R)].
  apply/setP => X; rewrite inE; apply/imsetP/eqP => [[v _ ->]|->]; last by exists (1, 0%R).
  apply/eqP; rewrite eq_porbit_mem; apply/porbitP.
  have : fconnect sigma (1, 0%R) v.
    by rewrite (eq_fconnect (permE _)) (fconnect_cycle (cycle_next uc) (mem_c _)).
  by move/iter_findex => <-; exists (findex sigma (1, 0%R) v); rewrite permX.
by rewrite /odd_perm one_orbit cards1 card_layered oddM (negbTE even_group).
Qed.

(** [Psi v] is the image of [sigma v] by R^-1. *)
Definition Psi := sigma * R^-1.

Lemma Psi_cases v : (Psi v == v) || (Psi v == delta v).
Proof.
rewrite permM !(canF_eq (permKV R)) !permE /rmul /= addr0 -2!mulgA -expgSr b3 mulg1.
move: (sigma_arc v); rewrite permE; case: (next c v) => y j; rewrite layeredE /=.
by case/andP => /orP[]/eqP-> /eqP->; rewrite !eqxx ?orbT.
Qed.

Lemma Psi3 : Psi ^+ 3 = 1.
Proof.
have step u : Psi u != u -> Psi u = delta u /\ Psi (delta u) != delta u.
  case/orP: (Psi_cases u) => /eqP Pu; first by rewrite Pu eqxx.
  move=> nPu; split=> //; apply: contra nPu => /eqP E.
  by rewrite Pu -(inj_eq (@perm_inj _ Psi)) E Pu.
apply/permP => v; rewrite permX perm1 /=.
have [Pv|/step[-> /step[-> /step[-> _]]]] := eqVneq (Psi v) v; first by rewrite !Pv.
exact: delta3.
Qed.

Lemma no_hamiltonian_cycle : False.
Proof.
by have := odd_permM Psi R; rewrite mulgKV (odd_perm_odd_order _ Psi3) // R_even sigma_odd.
Qed.

End Cycle.

(** Every directed cycle misses at least k vertices. *)
Lemma dicycle_bound (c : seq D) : dicycle c -> #|D| <= #|gT| * (#|D| - size c).
Proof.
move=> hc; have lec : size c <= #|D|.
  by have /card_uniqP<- := (andP (andP hc).2).2; rewrite max_card.
have {}lec : size c < #|D|.
  by rewrite ltn_neqAle lec andbT; apply/eqP => /(no_hamiltonian_cycle hc).
have [q qc] := dvdnP (dicycle_dvd hc); move: lec; rewrite qc card_layered ltn_pmul2r //.
by move=> lt_q; rewrite -mulnBl leq_mul2l leq_pmull ?orbT // subn_gt0.
Qed.

End Hamiltonian.
