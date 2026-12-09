(** * Independence equals upper irredundance in direct products of complete multipartite graphs

The inequality [α <= IR] is part of the domination chain of GraphTheory.  For the converse,
label the vertices of the product (labelling.v): each vertex gets the vector of the parts of its
coordinates, two vertices are adjacent iff their labels differ everywhere, and the parts are
sorted by nonincreasing size.  An irredundant set [S] splits into its lonely vertices
(no neighbour in [S]) and its social vertices, which have private neighbours.

- If some factor has at most two nonempty parts, the product is bipartite and the lonely
  vertices, the social vertices on one side and the private neighbours of the others form a
  stable set of size [#|S|].
- Otherwise, tensor vectors over [rat] (tensor_rank.v) bound the number [t] of social vertices:
  [rho c A + t + rho (-c) A <= 2^(n+1)], where [A] is the set of labels of the lonely vertices and
  [rho c A] the rank of their tensor vectors.  If [A] is nonempty, coordinate compressions
  (compression.v) and the shadow of the compressed family (shadow.v) give independent label
  families of weight at least [2^(n+1) + W A - 2 rho (±c) A], which gives [#|S| <= α].  If [A] is
  empty, [#|S| <= 2^(n+1) <= 3^n <= α] with three factors or more; with one or two factors a
  direct argument works, the extreme case being K3 x K3.

The proof is the one of the "retry" write-up of Graph-Theory-LLM-Proofs, simplified:
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_retry/1904.02595__00/output.md *)

From GraphTheory Require Import digraph sgraph dom coloring.
From GC.packing.AX_direct_product_multipartite_independence_equals_irredundance
  Require Import labelling irredundance.
From GC.packing.AX_direct_product_multipartite_independence_equals_irredundance Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** [α] of coloring.v is the [alpha] of dom.v, and [alpha <= Gamma <= IR]. *)
Lemma alpha_le_IR (G : sgraph) : α([set: G]) <= IR G.
Proof.
case: alphaP => S /maxstabset_stable stS.
apply: leq_trans (leq_trans (alpha_leq_Gamma G) (Gamma_leq_IR G)).
by rewrite eq_alpha_alpha1 cardwset1; apply: alpha_max.
Qed.

Theorem independence_equals_irredundance :
  main.AX_direct_product_multipartite_independence_equals_irredundance.
Proof.
move=> n H Hc; apply/eqP; rewrite eqn_leq alpha_le_IR /=.
have [k [lab [s [ladj lcard smono]]]] := product_labelling Hc.
rewrite eq_IR_IR1; have [S irrS <-] := IR_witness (ones (G := tensor_product_family H)).
by rewrite -cardwset1; apply: labelled_irredundant irrS.
Qed.
