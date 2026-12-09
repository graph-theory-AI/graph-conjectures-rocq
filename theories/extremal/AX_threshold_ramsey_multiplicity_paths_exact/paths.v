(** * Paths of a graph as sequences of vertices

A copy of the path [path_graph k] in a graph [G] is a sequence of [k] distinct vertices of [G] in
which consecutive vertices are adjacent, a [seq_simple_path] of GraphLib.  This file proves this
bridge for subgraphs ([subgraph_path_graphP]) and for injective homomorphisms, whose number is
the number of such [k]-tuples ([card_injective_homs_path]).  It shows that [path_graph k] has at
least two automorphisms for [2 <= k], the identity and the reversal ([automorphisms_path_graph]).
Finally, the two colour classes of a 2-colouring of the edges of [K_N] are a graph on ['I_N] and
its complement, so that [ramsey_arrows] for a path with 2 colours is a statement on all graphs
on ['I_N] and their complements ([ramsey_arrows_pathsP]). *)

From GraphTheory Require Import preliminaries digraph sgraph.
From mathcomp Require Import boot perm.
From GC.GraphLib Require Import misc(seq_simple_path) cycle(path_graph_edge).
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require main.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation sgraph_of_rel := main.sgraph_of_rel.
Abbreviation path_graph := main.path_graph.
Abbreviation edge_color_class := main.edge_color_class.
Abbreviation automorphisms := main.automorphisms.
Abbreviation ramsey_arrows := main.ramsey_arrows.
Abbreviation injective_homs := main.injective_homs.

(** ** Simple paths *)

Section SimplePaths.
Variable G : sgraph.
Implicit Types s : seq G.

Lemma seq_simple_pathE s : seq_simple_path s = [&& 0 < size s, uniq s & sorted (--) s].
Proof. by case: s => //= x s; rewrite andbC. Qed.

Lemma seq_simple_path_cons (x y : G) s :
  seq_simple_path [:: x, y & s] = [&& x -- y, x \notin y :: s & seq_simple_path (y :: s)].
Proof. by rewrite /= -!andbA; congr (_ && _); rewrite andbCA. Qed.

Lemma seq_simple_path_rev s : seq_simple_path (rev s) = seq_simple_path s.
Proof.
rewrite !seq_simple_pathE size_rev rev_uniq rev_sorted.
by case: s => //= x s; rewrite (eq_path (@sg_sym G)).
Qed.

(** The first [k] vertices of a simple path form a simple path. *)
Lemma seq_simple_path_take k s : 0 < k -> seq_simple_path s -> seq_simple_path (take k s).
Proof.
rewrite !seq_simple_pathE size_take => k0 /and3P[s0 us ss].
by rewrite take_uniq ?take_sorted // !andbT; case: ifP.
Qed.

End SimplePaths.

(** ** Copies of [path_graph k] *)

Lemma path_graphE (k : nat) (i j : path_graph k) :
  i -- j = (i.+1 == j :> nat) || (j.+1 == i :> nat).
Proof. exact: path_graph_edge. Qed.

Section PathGraph.
Variable k : nat.

(** A map from the vertices of [path_graph k] is a homomorphism if and only if the sequence of
    its values is sorted for adjacency. *)
Lemma path_graph_homP (G : sgraph) (f : path_graph k -> G) :
  (forall i j : path_graph k, i -- j -> f i -- f j) <-> sorted (--) [seq f i | i <- enum 'I_k].
Proof.
case: k f => [|n] f.
  by split=> [_|_ [] []//]; rewrite -[enum _]/(enum 'I_0) (size0nil (size_enum_ord 0)).
split=> [hf|/(sortedP (f ord0)) hs i j].
  apply/(sortedP (f ord0)) => i; rewrite size_map size_enum_ord => iS.
  rewrite !(nth_map ord0) -?enumT ?size_enum_ord ?(ltnW iS) //; apply: hf.
  by rewrite path_graphE !nth_enum_ord ?(ltnW iS) ?eqxx.
have h (a b : path_graph n.+1) : a.+1 = b :> nat -> f a -- f b.
  move=> ab; have := hs a; rewrite size_map size_enum_ord ab ltn_ord => /(_ isT).
  by rewrite !(nth_map ord0) -?enumT ?size_enum_ord ?ltn_ord // !nth_ord_enum.
by rewrite path_graphE => /orP[]/eqP/h; rewrite // sg_sym.
Qed.

(** The sequence of the values of a map from the vertices of [path_graph k]. *)
Lemma subgraph_path_graphP (G : sgraph) : 0 < k ->
  subgraph (path_graph k) G <-> exists2 s : seq G, seq_simple_path s & size s = k.
Proof.
move=> k0; split=> [[h hi hh]|[s ps sk]].
  exists [seq h i | i <- enum 'I_k]; last by rewrite size_map size_enum_ord.
  rewrite seq_simple_pathE size_map size_enum_ord k0 map_inj_uniq ?enum_uniq //=.
  apply/path_graph_homP => i j ij.
  by apply: hh (ij) _; rewrite (inj_eq hi) (sg_edgeNeq ij).
case: s ps sk => [|x0 s] // ps sk; set s' := x0 :: s in ps sk *.
have hs : [seq nth x0 s' (val i) | i <- enum 'I_k] = s'.
  by rewrite (map_comp (nth x0 s') val) val_enum_ord -sk map_nth_iota0 // take_size.
move: ps; rewrite seq_simple_pathE => /and3P[_ us ss].
exists (fun i : path_graph k => nth x0 s' i).
  by move=> i j /eqP; rewrite nth_uniq ?sk // => /eqP/val_inj.
by move=> i j ij _; move: i j ij; apply/path_graph_homP; rewrite hs.
Qed.

(** A sequence of at least [k] vertices that is a simple path gives a copy of [path_graph k]. *)
Lemma subgraph_path_graph_le (G : sgraph) (s : seq G) :
  0 < k -> k <= size s -> seq_simple_path s -> subgraph (path_graph k) G.
Proof.
move=> k0 ks ps; apply/subgraph_path_graphP => //.
by exists (take k s); rewrite ?seq_simple_path_take // size_take_min (minn_idPl ks).
Qed.

(** The injective homomorphisms from [path_graph k] are the simple paths on [k] vertices. *)
Lemma injective_homs_pathE (G : sgraph) (f : {ffun path_graph k -> G}) : 0 < k ->
  (f \in injective_homs (path_graph k) G) = seq_simple_path [seq f i | i <- enum 'I_k].
Proof.
move=> k0; rewrite inE seq_simple_pathE size_map size_enum_ord k0 /=; congr (_ && _).
apply/forallP/idP => [hf|].
  by apply/path_graph_homP => i j; move/forallP: (hf i) => /(_ j)/implyP.
by move/path_graph_homP => hf i; apply/forallP => j; apply/implyP/hf.
Qed.

(** The number of injective homomorphisms from [path_graph k] to [G] is the number of
    [k]-tuples of vertices of [G] that are simple paths. *)
Lemma card_injective_homs_path (G : sgraph) : 0 < k ->
  #|injective_homs (path_graph k) G| = #|[set t : k.-tuple G | seq_simple_path t]|.
Proof.
move=> k0; pose tup (f : {ffun path_graph k -> G}) : k.-tuple G := [tuple f i | i < k].
have tupE f : val (tup f) = [seq f i | i <- enum 'I_k].
  by rewrite -[LHS]map_tnth_enum; apply: eq_map => i; rewrite tnth_mktuple.
have tupI : injective tup.
  move=> f g e; apply/ffunP => i.
  by have := congr1 (fun t : k.-tuple G => tnth t i) e; rewrite !tnth_mktuple.
rewrite -(card_imset _ tupI); apply: eq_card => t; rewrite inE.
apply/imsetP/idP => [[f + ->]|pt]; first by rewrite injective_homs_pathE // tupE.
exists [ffun i => tnth t i]; last by apply: eq_from_tnth => i; rewrite tnth_mktuple ffunE.
rewrite injective_homs_pathE //; congr seq_simple_path: pt.
by rewrite -[LHS]map_tnth_enum; apply: eq_map => i; rewrite ffunE.
Qed.

(** The reversal of [path_graph k]. *)
Lemma rev_path_graphE (i j : path_graph k) :
  (rev_ord i : path_graph k) -- rev_ord j = i -- j.
Proof.
rewrite !path_graphE /= !subnSK // !eqn_sub2lE // 1?ltnW //.
by rewrite orbC; congr (_ || _); apply: eq_sym.
Qed.

(** [path_graph k] has at least two automorphisms, the identity and the reversal. *)
Lemma automorphisms_path_graph : 2 <= k -> 2 <= #|automorphisms (path_graph k)|.
Proof.
move=> k2; pose e : {perm path_graph k} := 1%g.
pose r : {perm path_graph k} := perm (@rev_ord_inj k).
have er : e != r.
  apply/eqP => /permP/(_ (Ordinal (ltnW k2)))/(congr1 val); rewrite perm1 permE /=.
  by move/eqP; rewrite eq_sym subn_eq0 leqNgt k2.
have sub : [set e; r] \subset automorphisms (path_graph k).
  apply/subsetP => p; rewrite !inE => /orP[]/eqP->; apply/forallP => i; apply/forallP => j.
    by rewrite /e !perm1.
  by rewrite !permE rev_path_graphE.
by have := subset_leq_card sub; rewrite cards2 er.
Qed.

End PathGraph.

(** ** Ramsey property of paths with two colours *)

(** A subgraph of [G] is a subgraph of [H] if [G] embeds into [H]. *)
Lemma subgraph_hom (F G H : sgraph) (f : G -> H) :
  injective f -> (forall x y : G, x -- y -> f x -- f y) -> subgraph F G -> subgraph F H.
Proof.
move=> fi fh [h hi hh]; exists (f \o h) => [|x y xy _]; first exact: inj_comp.
by apply/fh/hh; rewrite // (inj_eq hi) (sg_edgeNeq xy).
Qed.

(** The edges of the colour class [c]. *)
Lemma edge_color_classE (G : sgraph) (C : eqType) (col : {set G} -> C) (p : pred C) (x y : G) :
  (x : edge_color_class col p) -- y = (x -- y) && p (col [set x; y]).
Proof. by rewrite /edge_rel /= /main.del_edge_set_rel /= inE negbK. Qed.

(** ['K_N] arrows [path_graph k] with 2 colours if and only if every graph on ['I_N] or its
    complement contains [path_graph k]. *)
Lemma ramsey_arrows_pathsP (N k : nat) :
  ramsey_arrows 'K_N 2 (fun _ : 'I_1 => path_graph k) <->
  forall r : rel 'I_N,
    subgraph (path_graph k) (sgraph_of_rel r) \/ subgraph (path_graph k) (compl (sgraph_of_rel r)).
Proof.
split=> [arr r|hr col].
  pose col (e : {set 'K_N}) : 'I_2 := if e \in E(sgraph_of_rel r) then ord0 else ord_max.
  have [_ [[[|[|//]] c] p]] := arr col; [left|right]; move: p;
    apply: subgraph_hom => [|x y]; try exact: inj_id;
    rewrite edge_color_classE /col (@in_edges (sgraph_of_rel r)).
    by case: ifP => // _; rewrite andbF.
  by case/andP=> xy; case: ifP => // /negbT nxy _; apply/andP.
pose r (x y : 'I_N) := col [set x; y] == ord0.
have rE x y : (x : sgraph_of_rel r) -- y = (x != y) && (col [set x; y] == ord0).
  by rewrite /edge_rel /= /r setUC orbb.
exists ord0; case: (hr r) => p; [exists ord0|exists ord_max]; move: p;
  apply: subgraph_hom => [|x y]; try exact: inj_id; rewrite edge_color_classE.
  by rewrite rE.
rewrite /edge_rel /= rE => /andP[-> /=].
by case: (col _) => -[|[|//]].
Qed.
