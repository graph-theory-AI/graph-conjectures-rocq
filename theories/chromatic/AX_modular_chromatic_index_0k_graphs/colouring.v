(** * Counting lemmas for modular edge-colourings

For a graph [G], a colouring [col] of its edges with [q] colours and [k > 1], we prove:
- the colour degrees of a vertex [v] add up to its degree,
- if every colour degree is 0 or 1 modulo [k] (so that a sum of colour degrees is congruent to
  the number of its non-zero terms, [sum_mod_count]) and [k] divides the degree of [v] > 0, at
  least [k] colours are seen at [v],
- if [X] is a bipartition (every edge has exactly one end in [X]), the colour degrees in colour
  [c] of the vertices of [X] add up to the number of edges of colour [c]. *)

From GraphTheory Require Import preliminaries digraph sgraph connectivity.
From GC.GraphLib Require Import misc(card_incident_edges, sum_mod_count).
From GC.chromatic.AX_modular_chromatic_index_0k_graphs Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation colour_degree := main.colour_degree.

Section Colouring.
Variables (G : sgraph) (q : nat) (col : {set G} -> 'I_q).

Lemma sum_colour_degree (v : G) : \sum_(c < q) colour_degree col v c = #|N(v)|.
Proof.
rewrite -card_incident_edges -sum1_card (partition_big col predT) //=.
by apply: eq_bigr => c _; apply: eq_bigl => e; rewrite inE andbA.
Qed.

(** If every edge has exactly one end in [X], every edge of colour [c] is counted once. *)
Lemma sum_colour_degree_side (X : {set G}) (c : 'I_q) : bipartition X ->
  \sum_(v in X) colour_degree col v c = #|[set e in E(G) | col e == c]|.
Proof.
move=> hX; rewrite -sum1_card (exchange_big_dep (fun e => (e \in E(G)) && (col e == c))) /=.
  by move=> v e _ /and3P[-> _ ->].
apply: eq_big => [e|e /andP[/edgesP[x [y [-> xy]]] ce]]; first by rewrite inE.
rewrite (eq_bigl (fun v => (v \in [set x; y]) && (v \in X))) => [v|].
  by rewrite in_edges xy ce andbT andbC.
rewrite big_mkcondr big_setU1 ?big_set1 ?inE ?(sg_edgeNeq xy) //=.
by rewrite (hX x y xy); case: (y \in X).
Qed.

Variable k : nat.
Hypothesis k_gt1 : 1 < k.
Hypothesis col_ok : forall v c, colour_degree col v c = 0 \/ colour_degree col v c %% k = 1.

(** At least [k] colours are seen at a vertex of positive degree divisible by [k]. *)
Lemma k_le_colours (v : G) :
  k %| #|N(v)| -> 0 < #|N(v)| -> k <= \sum_(c < q) (0 < colour_degree col v c).
Proof.
move=> kd dpos; apply: dvdn_leq; last first.
  by rewrite /dvdn -(sum_mod_count predT k_gt1 (col_ok v)) sum_colour_degree.
move: dpos; rewrite -sum_colour_degree !lt0n !sum_nat_eq0; apply: contra => /forallP h.
by apply/forallP => c; move: (h c); case: posnP.
Qed.

End Colouring.
