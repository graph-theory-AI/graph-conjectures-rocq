(** * The threshold Ramsey multiplicity of even paths is not k!/2

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks/2108.00991__00/output.md
(even case only), with a proof of the Gerencser-Gyarfas theorem that it cites.

Let [k = 2l] with [l >= 2].  The Ramsey number of [path_graph (2l)] with 2 colours is [3l - 1]:
every 2-colouring of the edges of [K_(3l-1)] has a monochromatic path on [2l] vertices
(gerencser_gyarfas.v), and some 2-colouring of [K_N] has none for [N <= 3l - 2] (lower.v).  Some
graph [G] on [3l - 1] vertices has, with its complement, fewer than [(2l)!] injective
homomorphisms from [path_graph (2l)] (count.v).  Since [path_graph (2l)] has at least two
automorphisms (paths.v), [2 mono_copy_count (path_graph (2l)) G < (2l)!].  So the threshold
multiplicity [m] satisfies [2m < (2l)!], and the conjectured value [2m = k!] fails for every even
[k >= 4]. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From mathcomp Require Import boot perm.
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require Import
  main(AX_threshold_ramsey_multiplicity_paths_exact).
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require Import
  paths gerencser_gyarfas lower count.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation ramsey_number := main.ramsey_number.
Abbreviation threshold_multiplicity := main.threshold_multiplicity.
Abbreviation mono_copy_count := main.mono_copy_count.

(** The Ramsey number of [path_graph (2l)] with 2 colours is [3l - 1]. *)
Lemma ramsey_number_path (l R : nat) : 0 < l ->
  ramsey_number 2 (fun _ : 'I_1 => path_graph (2 * l)) R -> R = 3 * l - 1.
Proof.
move=> l0 [arr low]; apply/eqP; rewrite eqn_leq; apply/andP; split.
  by rewrite leqNgt; apply/negP => /low; apply; exact: path_ramsey_upper.
rewrite leqNgt; apply/negP => R3; apply: path_ramsey_lower arr => //.
rewrite -ltnS -subSn //; apply: leq_trans (leq_pmulr 3 l0) => //.
Qed.

(** Twice the number of monochromatic copies of [path_graph k] is at most the number of
    labelled ones. *)
Lemma mono_copy_count_path (k : nat) (G : sgraph) : 2 <= k ->
  2 * mono_copy_count (path_graph k) G <=
  #|injective_homs (path_graph k) G| + #|injective_homs (path_graph k) (compl G)|.
Proof.
move=> /automorphisms_path_graph; rewrite /mono_copy_count /main.copy_count.
move: #|automorphisms _| => a a2.
have h n : 2 * (n %/ a) <= n.
  by rewrite mulnC (leq_trans _ (leq_divM n a)) // leq_mul2l a2 orbT.
by rewrite mulnDr leq_add ?h.
Qed.

Theorem disproof : ~ AX_threshold_ramsey_multiplicity_paths_exact.
Proof.
case=> K hK; have [l l2 Kl] : exists2 l, 2 <= l & K <= 2 * l.
  exists K.+2 => //; rewrite mul2n -addnn (leq_trans (leqnSn K)) //.
  by rewrite (leq_trans (leqnSn _)) ?leq_addl.
have [m [R [rn lowm _]]] := hK _ Kl; rewrite oddM andFb => em.
have [G GR Gl] := count_graph_exists l2.
have := lowm G; rewrite GR (ramsey_number_path (ltnW l2) rn) => /(_ erefl) mG.
have k2 : 2 <= 2 * l by rewrite (leq_trans l2) // leq_pmull.
have := leq_ltn_trans (mono_copy_count_path G k2) Gl.
by rewrite -em ltnNge leq_mul2l mG.
Qed.
