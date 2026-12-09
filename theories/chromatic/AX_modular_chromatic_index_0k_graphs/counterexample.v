(** * 0_k-graphs with no modular edge-colouring with fewer than 7k/6 colours

Let [Q] be the graph made of two 4-cycles 0-1-2-3 and 0-4-5-6 sharing the vertex 0.  It is
bipartite with sides {1, 3, 4, 6} and {0, 2, 5}, and its degrees are 4, 2, ..., 2.  Its blow-up
[Q[j]] replaces every vertex by [j] independent copies: (a, i) and (b, i') are adjacent when [a]
and [b] are adjacent in [Q].  Its degrees are [2j] and [4j], so it is a 0_k-graph for [k = 2j].

Let [col] be a modular edge-colouring of [Q[j]] with [q] colours.  Write [d_c(v)] for the number
of edges of colour [c] at [v], and say that [v] sees [c] when [d_c(v) > 0].
- Every vertex sees at least [k = 2j] colours ([k_le_colours]).
- Every colour [c] is seen by at most [6j] vertices.  Since every edge has exactly one end in the
  side [X] of size [4j], the sums of [d_c] over [X] and over its complement (of size [3j]) are both
  the number of edges of colour [c].  As [d_c(v)] is 0 or 1 modulo [k], the numbers [x] and [y] of
  vertices of [X] and of its complement that see [c] are congruent modulo [2j], and [x <= 4j],
  [y <= 3j] then give [x + y <= 6j].
Counting the pairs (v, c) such that [v] sees [c] gives [7j * 2j <= q * 6j], that is [7j <= 3q].
So [7q <= 8k = 16j] is impossible, while the conjecture with [m = 7] asks for such a [q] for every
large enough [k].

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks/2507.04254__00/output.md
(gpt-5.6-sol), simplified: the same graph, presented as a blow-up of two 4-cycles sharing a
vertex, and a shorter count based on "every colour is seen by at most 6j vertices". *)

From GraphTheory Require Import digraph sgraph connectivity.
From GC.GraphLib Require Import misc chromatic(sgraph_blowup, sgraph_blowup_deg).
From GC.chromatic.AX_modular_chromatic_index_0k_graphs Require Import colouring.
From GC.chromatic.AX_modular_chromatic_index_0k_graphs Require main.
From mathcomp Require Import boot zify_ssreflect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation modular_edge_colourable := main.modular_edge_colourable.

(** ** The graph [Q] and its finite properties

Finite facts are decided on lists of natural numbers. *)

Definition qedges : seq (nat * nat) :=
  [:: (0, 1); (1, 2); (2, 3); (3, 0); (0, 4); (4, 5); (5, 6); (6, 0)].

Definition Q : sgraph := edge_list_graph 7 qedges.

(** The adjacency of [Q], on natural numbers. *)
Definition qadj (x y : nat) : bool := (x != y) && (((x, y) \in qedges) || ((y, x) \in qedges)).

(** The side {1, 3, 4, 6} of the bipartition of [Q]. *)
Definition qside (x : nat) : bool := x \in [:: 1; 3; 4; 6].

Lemma qside_bip (a b : Q) : a -- b -> qside a = ~~ qside b.
Proof.
have h : all (fun x => all (fun y => qadj x y ==> (qside x == ~~ qside y)) (iota 0 7)) (iota 0 7).
  by [].
by move: (ord_all2 a b h) => /implyP/[apply]/eqP.
Qed.

Lemma Q_deg (a : Q) : (2 %| #|N(a)|) && (0 < #|N(a)|).
Proof.
have h : all (fun x => (2 %| count (qadj x) (iota 0 7)) && (0 < count (qadj x) (iota 0 7)))
  (iota 0 7) by [].
by rewrite -[N(a)]/[set b : 'I_7 | qadj a b] card_ord_count (ord_all a h).
Qed.

Lemma card_qside : #|[set a : 'I_7 | qside a]| = 4.
Proof. by rewrite card_ord_count. Qed.

(** ** Arithmetic *)

Lemma mod_le6 (j x y : nat) : x <= 4 * j -> y <= 3 * j -> x = y %[mod 2 * j] -> x + y <= 6 * j.
Proof.
move=> hx hy; case: (leqP y x) => [yx|]; last by lia.
move/eqP; rewrite eqn_mod_dvd // => dv.
by have [|/dvdn_leq/(_ dv)] := posnP (x - y); lia.
Qed.

(** ** The blow-up [Q[j]] has no modular edge-colouring with [q <= 16j/7] colours *)

Lemma blowup_not_colourable (j q : nat) :
  0 < j -> 7 * q <= 8 * (2 * j) -> ~ modular_edge_colourable (sgraph_blowup Q j) (2 * j) q.
Proof.
move=> j0 hq [col col_ok]; have k1 : 1 < 2 * j by lia.
pose d v c := colour_degree col v c.
pose X := [set u : sgraph_blowup Q j | qside u.1].
have hX : bipartition X by move=> x y; rewrite !inE; exact: qside_bip.
have cG : #|sgraph_blowup Q j| = 7 * j by rewrite (card_prod 'I_7 'I_j) !card_ord.
have cX : #|X| = 4 * j.
  rewrite (_ : X = setX [set a : 'I_7 | qside a] setT) ?cardsX ?cardsT ?card_ord ?card_qside //.
  by apply/setP => -[a i]; rewrite !inE andbT.
have cXC : #|~: X| = 3 * j by have := cardsC X; rewrite cX cG; lia.
have le_card (A : {set sgraph_blowup Q j}) c : \sum_(v in A) (0 < d v c) <= #|A|.
  by rewrite -sum1_card; apply: leq_sum => v _; exact: leq_b1.
(* Every colour is seen by at most 6j vertices. *)
have seen c : \sum_v (0 < d v c) <= 6 * j.
  rewrite (bigID (mem X)) /= (eq_bigl (mem (~: X)) _ (fun v => esym (in_setC v X))).
  apply: mod_le6; rewrite -?cX -?cXC ?le_card //.
  rewrite -(sum_mod_count (mem X) k1 (col_ok^~ c)) -(sum_mod_count (mem (~: X)) k1 (col_ok^~ c)).
  by rewrite (sum_colour_degree_side _ _ hX) (sum_colour_degree_side _ _ (bipartitionC hX)).
(* Every vertex sees at least 2j colours. *)
have sees : \sum_(v : sgraph_blowup Q j) 2 * j <= \sum_v \sum_(c < q) (0 < d v c).
  apply: leq_sum => v _; have /andP[dv dpos] := Q_deg v.1.
  by apply: k_le_colours; rewrite // sgraph_blowup_deg ?dvdn_mul ?muln_gt0 ?dpos.
have : \sum_(c < q) \sum_v (0 < d v c) <= \sum_(c < q) 6 * j by apply: leq_sum => c _.
rewrite -exchange_big => /(leq_trans sees).
by rewrite !sum_nat_const card_ord cG; nia.
Qed.

(** The conjecture fails for [m = 7]: take [k = 2j] with [j = k0 + 1]. *)
Lemma counterexample : ~ main.AX_modular_chromatic_index_0k_graphs.
Proof.
move=> /(_ 7 isT) [k0 hk]; pose j := k0.+1.
have [|v|q [hq]] := hk (2 * j) _ (sgraph_blowup Q j); first by lia.
  by rewrite sgraph_blowup_deg; apply: dvdn_mul => //; case/andP: (Q_deg v.1).
by apply: blowup_not_colourable.
Qed.
