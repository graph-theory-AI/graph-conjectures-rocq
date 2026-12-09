(** * [χ(G^(3/3)) <= 2 Delta G + 1] when [Delta G >= 2]

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/chromatic_number_of_frac_3_3_power_of_graph/output.md
(gpt-6.2-astra), simplified.  The reduction to connected regular graphs is avoided: the
vertices of degree [Delta G] (the full vertices) play the role of all vertices, and the
complete bipartite components need no separate colouring.

Outline.  Take a maximal stable set [S] with the most edges outside [S] ([typing.redges]).  By
Hall's theorem the full vertices of [S] have distinct neighbours [p s] ([hall.full_matching]),
and every vertex [x] outside [S] has a neighbour [f x] in [S], with [f (p s) = s]
([hall.parent_ex]).  A typing [tau : G -> bool] agrees on [s] and [p s] and gives every full
vertex outside [S] a neighbour other than its parent of the other type ([typing.typing]).  The
3-subdivision is then coloured greedily from lists of [2 Delta G + 1] colours
([coloring.coloring_bound]); its 3/3-power is a subgraph of the conflict graph of [arcs]. *)

From GraphTheory Require Import preliminaries digraph sgraph dom coloring.
From GC.homomorphism.OPG_fractional_power_chromatic_3_3_2_delta Require Import main.
From GC.homomorphism.OPG_fractional_power_chromatic_3_3_2_delta Require Import hall typing.
From GC.homomorphism.OPG_fractional_power_chromatic_3_3_2_delta Require coloring.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Theorem fractional_power_bound (G : sgraph) :
  2 <= Delta G -> χ([set: fractional_power G 3 3]) <= 2 * Delta G + 1.
Proof.
move=> D2; have [S0 S0max _] := maxset_exists (stable0 G).
case: (@arg_maxnP _ S0 (maxset (@stable G)) (fun S : {set G} => redges S)) => // S Smax Sopt.
have Sst : stable S by case/maxsetP: Smax.
pose Sf := [set s in S | full s].
have [p [pN pinj]] : exists p : G -> G, {in Sf, forall s, s -- p s} /\ {in Sf &, injective p}.
  by apply: full_matching; [apply: ltnW | move=> s /setIdP[]].
have SfS : Sf \subset S by apply/subsetP => s /setIdP[].
have [f [fS fN fp]] := parent_ex Smax SfS pN pinj.
have [tau [T1 T2]] := typing D2 Smax Sopt pN pinj fS fN fp.
exact: coloring.coloring_bound D2 Sst pN fS fN fp T1 T2.
Qed.
