(** * Ramsey numbers of even paths, lower bound

For [0 < l] and [N <= 3l - 2], some 2-colouring of the edges of [K_N] has no monochromatic path
on [2l] vertices ([path_ramsey_lower]).  Split ['I_N] into [A], the vertices [i < 2l - 1], and
[B], the others, so that [|B| <= l - 1].  Red edges are the pairs inside [A] or inside [B] (the
graph [lower_graph l N]), blue edges are the pairs between [A] and [B] (its complement).  A red
path stays in [A] or in [B], so it has at most [2l - 1] vertices.  A blue path alternates between
[A] and [B], so it has at most [2|B| + 1 <= 2l - 1] vertices. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From mathcomp Require Import boot.
From GC.GraphLib Require Import misc(seq_simple_path, seq_simple_pathE).
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require main.
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require Import paths.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Two vertices of ['I_N] are on the same side of the partition [{i < 2l - 1}], [{i >= 2l - 1}]. *)
Definition lower_rel (l N : nat) : rel 'I_N := fun i j => (i < 2 * l - 1) == (j < 2 * l - 1).

(** The red graph: two disjoint cliques on [2l - 1] and [N - (2l - 1)] vertices. *)
Definition lower_graph (l N : nat) : sgraph := sgraph_of_rel (@lower_rel l N).

(** At most [a] distinct vertices of ['I_N] are in [{i < a}], at most [N - a] are not. *)
Lemma count_side (N a : nat) (b : bool) (s : seq 'I_N) :
  uniq s -> count (fun i : 'I_N => b == (i < a)) s <= if b then a else N - a.
Proof.
move=> us; rewrite -size_filter -(size_map val).
have ut : uniq (map val (filter (fun i : 'I_N => b == (i < a)) s)).
  by rewrite map_inj_uniq ?filter_uniq //; apply: val_inj.
case: b ut => ut.
  rewrite -[a in _ <= a](size_iota 0); apply: uniq_leq_size ut _ => y /mapP[i].
  by rewrite mem_filter => /andP[/eqP ia _] ->; rewrite mem_iota -ia.
rewrite -(size_iota a (N - a)); apply: uniq_leq_size ut _ => y /mapP[i].
rewrite mem_filter => /andP[/eqP/esym/negbT + _] ->; rewrite -leqNgt mem_iota => -> /=.
by rewrite -maxnE leq_max ltn_ord orbT.
Qed.

(** In a sequence alternating between [p] and [~~ p], at least half of the elements are in [p]. *)
Lemma count_alternating (T : Type) (p : pred T) (x : T) (s : seq T) :
  path (fun y z => p y != p z) x s -> size (x :: s) <= (count p (x :: s)).*2 + ~~ p x.
Proof.
elim: s x => [|y s IH] x /=; first by case: (p x).
case/andP=> + /IH /=; case: (p x); case: (p y) => //= _.
all: by rewrite add0n addn0 add1n doubleS addn1 !ltnS.
Qed.

(** The second side [B] has fewer than [l] vertices. *)
Lemma side_B (l N : nat) : 0 < l -> N <= 3 * l - 2 -> N - (2 * l - 1) < l.
Proof.
case: l => // m _; rewrite !mulnS subn1 /= ltnS leq_subLR => /leq_trans; apply.
by rewrite addSn (mulSnr 2).
Qed.

(** A red path stays in [A] or in [B], so it has at most [2l - 1] vertices. *)
Lemma lower_red (l N : nat) : 0 < l -> N <= 3 * l - 2 ->
  ~ subgraph (path_graph (2 * l)) (lower_graph l N).
Proof.
move=> l0 lN /subgraph_path_graphP; rewrite muln_gt0 l0 => /(_ isT)[[|x s] //].
rewrite seq_simple_pathE => /and3P[_ us /= ps] sl.
have tr : transitive (@lower_rel l N) by move=> y z t; rewrite /lower_rel => /eqP-> /eqP->.
have /(order_path_min tr) h : path (@lower_rel l N) x s.
  by apply: sub_path ps => y z /andP[_ /orP[]] //; rewrite /lower_rel eq_sym.
have /[!all_count]/eqP : all (@lower_rel l N x) (x :: s) by rewrite /= h /lower_rel eqxx.
have := count_side (2 * l - 1) (x < 2 * l - 1) us => /[swap] -> /=; rewrite sl.
case: ifP => _; first by rewrite leqNgt ltn_subrL muln_gt0 l0.
by rewrite leqNgt (ltn_trans (side_B l0 lN) (ltn_Pmull _ l0)).
Qed.

(** A blue path alternates between [A] and [B], so it has at most
    [2(N - (2l - 1)) + 1 <= 2l - 1] vertices. *)
Lemma lower_blue (l N : nat) : 0 < l -> N <= 3 * l - 2 ->
  ~ subgraph (path_graph (2 * l)) (compl (lower_graph l N)).
Proof.
move=> l0 lN /subgraph_path_graphP; rewrite muln_gt0 l0 => /(_ isT)[[|x s] //].
rewrite seq_simple_pathE => /and3P[_ us /= ps] sl.
pose p (i : 'I_N) := false == (i < 2 * l - 1).
have /(@count_alternating 'I_N p) : path (fun y z => p y != p z) x s.
  apply: sub_path ps => y z /andP[yz]; rewrite /edge_rel /= yz /lower_rel /p.
  by case: (y < _); case: (z < _).
have := leq_ltn_trans (count_side (2 * l - 1) false us) (side_B l0 lN).
rewrite -leq_double => c; rewrite /= sl mul2n leqNgt => /negP; apply; apply: leq_trans c.
by rewrite doubleS -addn2 ltn_add2l; case: (~~ p x).
Qed.

(** Some 2-colouring of the edges of [K_N] has no monochromatic path on [2l] vertices. *)
Corollary path_ramsey_lower (l N : nat) : 0 < l -> N <= 3 * l - 2 ->
  ~ ramsey_arrows 'K_N 2 (fun _ : 'I_1 => path_graph (2 * l)).
Proof.
move=> l0 lN /ramsey_arrows_pathsP/(_ (@lower_rel l N)).
by case=> [/(lower_red l0 lN)|/(lower_blue l0 lN)].
Qed.
