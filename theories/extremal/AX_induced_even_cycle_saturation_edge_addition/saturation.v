(** * Edge-addition half of induced saturation for even cycles

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks/2505.24100__00/output.md
(gpt-5.6-sol), simplified: the graph has five columns instead of t - 1, a single path design
serves every non-edge, and a maximum-height argument replaces the closed-trail argument.

For t >= 6, let m = 2t - 3 and G = K_5 box C_m [KC m].  The vertices (0, 0) and (0, 2) of G are
not adjacent.  G has no induced cycle of length 2t - 2 = m + 1 [no_cycle].  Every non-edge xy is
the pair of ends of an induced path on m + 1 vertices, so that adding the edge xy creates an
induced cycle of length m + 1 [nonedge_copy]. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From GC.extremal.AX_induced_even_cycle_saturation_edge_addition Require Import graph no_cycle.
From GC.extremal.AX_induced_even_cycle_saturation_edge_addition Require Import paths.
From GC.extremal.AX_induced_even_cycle_saturation_edge_addition Require main.
From mathcomp Require Import boot zify_ssreflect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Theorem saturation : main.AX_induced_even_cycle_saturation_edge_addition.
Proof.
move=> t t6; have -> : 2 * t - 2 = (2 * t - 3).+1 by lia.
set m := 2 * t - 3; have m5 : 4 < m by lia.
have odd_m : odd m by rewrite /m (_ : 2 * t - 3 = (t - 2).*2.+1) ?odd_double //; lia.
exists (KC m); split; [| exact: no_cycle | exact: nonedge_copy].
have m_pos : 0 < m by lia.
have [w w'] : 0 <= 2 < 0 + m /\ 0 < 2 < 0 + m by lia.
exists (ord0, ord m_pos 0), (ord0, ord m_pos 2).
rewrite xpair_eqE KC_edge /= (ord_eq m_pos w) (ord_adj m_pos w') andbF /=.
by split => //; lia.
Qed.
