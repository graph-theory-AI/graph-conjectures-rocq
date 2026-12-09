(** * Digraphs

Digraphs are those of GraphTheory ([diGraph]): a finite type of vertices with a boolean
edge relation [--].  Digons and loops are allowed, parallel edges are not represented.
Edges are called arcs here.

Classes of digraphs are predicates on [D : diGraph]: [irreflexive (@edge_rel D)] (no loop),
[oriented D] (no loop, no digon), [tournament D].  The following notions are those of
GraphTheory: [N(v)] (out-neighbourhood), [num_edges D], [induced A] (induced subdigraph, with
[induced [set~ v]] for the deletion of [v]), [is_dhom f] (homomorphism), [D1 ≃ D2]
(isomorphism) and [H ⇀ D] (induced copy of [H] in [D]), the latter two being types, hence
[inhabited (D1 ≃ D2)] and [inhabited (H ⇀ D)] in propositions. *)

(* [digraph] comes last: [induced] and [induced_rel] are those of digraphs, not of sgraphs *)
From GraphTheory Require Import preliminaries sgraph coloring digraph.
From mathcomp Require Import boot perm.
From GC.GraphLib Require Import misc homomorphism.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Definitions *)

(** ** Classes of digraphs *)

(** [D] is oriented: it has no digon, and no loop. *)
Definition oriented (D : diGraph) : Prop :=
  forall x y : D, x -- y -> ~~ (y -- x).

(** [D] is a tournament: it has no loop, and exactly one arc between any two distinct vertices. *)
Definition tournament (D : diGraph) : Prop :=
  irreflexive (@edge_rel D) /\ forall x y : D, (x != y) = (x -- y) (+) (y -- x).

(** [D] is a transitive tournament. *)
Definition is_transitive_tournament (D : diGraph) : Prop :=
  tournament D /\ transitive (@edge_rel D).

(** The transitive tournament on [n] vertices. *)
Definition transitive_tournament (n : nat) : diGraph := DiGraph [rel u v : 'I_n | u < v].

(** The directed cycle on [n] vertices, with an arc from [i] to [i + 1 mod n] ([2 <= n] is
    meant: [n = 1] gives a loop). *)
Definition dicycle_digraph (n : nat) : diGraph := DiGraph (fun i j : 'I_n => ordS i == j).

(** ** Underlying graph *)

(** The underlying simple graph of [D]: arcs without direction, loops ignored. *)
Definition underlying (D : diGraph) : sgraph := sgraph_of_rel (@edge_rel D).

(** [D] is an orientation of a tree (with at least one vertex). *)
Definition oriented_tree (D : diGraph) : Prop :=
  [/\ (0 < #|D|)%N, oriented D & is_tree [set: underlying D]].

(** [D] is an orientation of a star. *)
Definition oriented_star (D : diGraph) : Prop :=
  oriented D /\
  exists c : underlying D,
    (forall v : underlying D, v != c -> c -- v) /\
    (forall u v : underlying D, u != c -> v != c -> u != v -> ~~ (u -- v)).

(** [D] is an orientation of the path with [k] edges. *)
Definition oriented_path (D : diGraph) (k : nat) : Prop :=
  oriented D /\ inhabited (underlying D ≃ path_graph k.+1).

(** ** Neighbourhoods and degrees *)

(** Out-degree. *)
Definition outdeg (D : diGraph) (v : D) : nat := #|N(v)|.

(** In-degree. *)
Definition indeg (D : diGraph) (v : D) : nat := #|[set u | u -- v]|.

(** Second out-neighbourhood: the vertices at distance exactly two from [v]. *)
Definition second_outneigh (D : diGraph) (v : D) : {set D} :=
  NS(N(v)) :\: N[v].

(** The minimum out-degree of [D] is at least [k]. *)
Definition min_outdeg_ge (D : diGraph) (k : nat) : Prop := forall v : D, (k <= outdeg v)%N.

(** The minimum in-degree and the minimum out-degree of [D] are at least [k]. *)
Definition min_semidegree_ge (D : diGraph) (k : nat) : Prop :=
  forall v : D, (k <= outdeg v)%N /\ (k <= indeg v)%N.

(** [D] is [d]-diregular: all in-degrees and out-degrees are equal to [d]. *)
Definition diregular (D : diGraph) (d : nat) : bool :=
  [forall v : D, (outdeg v == d) && (indeg v == d)].

(** Each vertex has as many in-neighbours as out-neighbours (such a digraph is also called
    eulerian, connected or not). *)
Definition balanced_digraph (D : diGraph) : bool := [forall v : D, indeg v == outdeg v].

(** Each vertex is a source or a sink. *)
Definition antidirected (D : diGraph) : Prop := forall v : D, indeg v = 0 \/ outdeg v = 0.

(** ** Arcs *)

(** The set of arcs. *)
Definition arcs (D : diGraph) : {set D * D} := [set p | p.1 -- p.2].

(** The digraph on [T] with arc set [A]. *)
Definition digraph_of_arcs (T : finType) (A : {set T * T}) : diGraph :=
  DiGraph (fun x y : T => (x, y) \in A).

(** The arcs from [B] to its complement. *)
Definition outcut (D : diGraph) (B : {set D}) : {set D * D} :=
  [set p : D * D | [&& p.1 \in B, p.2 \notin B & p.1 -- p.2]].

(** ** Operations *)

(** Reversal of all arcs. *)
Definition converse (D : diGraph) : diGraph := DiGraph [rel u v : D | v -- u].

(** Deletion of the arcs of [F]. *)
Definition del_arcs (D : diGraph) (F : {set D * D}) : diGraph :=
  DiGraph (fun u v : D => (u -- v) && ((u, v) \notin F)).

(** Reversal of the arc [a]. *)
Definition reverse_arc (D : diGraph) (a : D * D) : diGraph :=
  DiGraph (fun u v : D => if (u == a.1) && (v == a.2) then false
                          else if (u == a.2) && (v == a.1) then true else u -- v).

(** Switching: reversal of the arcs with exactly one end in [S]. *)
Definition digraph_switch (D : diGraph) (S : {set D}) : diGraph :=
  DiGraph (fun u v : D => if (u \in S) (+) (v \in S) then v -- u else u -- v).

(** Disjoint union. *)
Definition digraph_sum (D1 D2 : diGraph) : diGraph :=
  DiGraph (fun x y : D1 + D2 =>
    match x, y with
    | inl a, inl b => a -- b
    | inr a, inr b => a -- b
    | _, _ => false
    end).

(** D1 => D2: disjoint union, plus all the arcs from [D1] to [D2]. *)
Definition digraph_join (D1 D2 : diGraph) : diGraph :=
  DiGraph (fun x y : D1 + D2 =>
    match x, y with
    | inl a, inl b => a -- b
    | inr a, inr b => a -- b
    | inl _, inr _ => true
    | inr _, inl _ => false
    end).

(** Δ(D1,D2,D3): substitution of [D1], [D2], [D3] in the three vertices of a directed triangle
    (all the arcs from [D1] to [D2], from [D2] to [D3] and from [D3] to [D1]). *)
Definition c3_subst (D1 D2 D3 : diGraph) : diGraph :=
  DiGraph (fun x y : D1 + D2 + D3 =>
    match x, y with
    | inl (inl a), inl (inl a') => a -- a'
    | inl (inr b), inl (inr b') => b -- b'
    | inr c, inr c' => c -- c'
    | inl (inl _), inl (inr _) => true
    | inl (inr _), inr _ => true
    | inr _, inl (inl _) => true
    | _, _ => false
    end).

(** Δ(1,2,2): the vertices of a directed triangle are replaced by one vertex, one arc, one arc. *)
Definition delta_1_2_2 : diGraph :=
  c3_subst (transitive_tournament 1) (transitive_tournament 2) (transitive_tournament 2).

(** Substitution of [D2] for the vertex [u] of [D1]. *)
Definition digraph_subst (D1 : diGraph) (u : D1) (D2 : diGraph) : diGraph :=
  DiGraph (fun a b : {x : D1 | x != u} + D2 =>
    match a, b with
    | inl x, inl y => val x -- val y
    | inr x, inr y => x -- y
    | inl x, inr _ => val x -- u
    | inr _, inl y => u -- val y
    end).

(** Blow-up: each vertex is replaced by [k] copies without arcs between them. *)
Definition digraph_blowup (D : diGraph) (k : nat) : diGraph :=
  DiGraph (fun a b : D * 'I_k => a.1 -- b.1).

(** Lexicographic product D[T_m] by the transitive tournament on [m] vertices: each vertex is
    replaced by a transitive tournament (arcs from smaller to larger labels), with all the arcs
    from the block of [v] to the block of [w] for each arc [v -> w]. *)
Definition tt_blowup (D : diGraph) (m : nat) : diGraph :=
  DiGraph (fun x y : D * 'I_m => (x.1 -- y.1) || ((x.1 == y.1) && (x.2 < y.2))).

(** ** Directed paths and cycles *)

(** The vertices [x :: s] form a directed path (from [x] to [last x s], of length [size s]). *)
Definition dipath (D : diGraph) (x : D) (s : seq D) : bool := seq_simple_path (x :: s).

(** The vertices [c] form a directed cycle, of length [size c] (a loop or a digon is one). *)
Definition dicycle (D : diGraph) (c : seq D) : bool := ~~ nilp c && ucycleb (--) c.

(** The arcs of the directed path [x :: s]. *)
Definition dipath_arcs (D : diGraph) (x : D) (s : seq D) : {set D * D} :=
  [set p in zip (x :: s) s].

(** The arcs of the directed cycle [c]. *)
Definition dicycle_arcs (D : diGraph) (c : seq D) : {set D * D} :=
  [set p : D * D | (p.1 \in c) && (next c p.1 == p.2)].

(** [D] has a directed path of length [k]. *)
Definition has_dipath (D : diGraph) (k : nat) : bool :=
  [exists x : D, exists t : k.-tuple D, dipath x t].

(** The maximum length of a directed path of [D] (0 if [D] is empty). *)
Definition longest_dipath_length (D : diGraph) : nat :=
  \max_(k < #|D| | has_dipath D k) (k : nat).

(** [c] is a directed cycle of maximum length. *)
Definition longest_dicycle (D : diGraph) (c : seq D) : Prop :=
  dicycle c /\ forall d : seq D, dicycle d -> (size d <= size c)%N.

(** [c] is a Hamiltonian directed cycle. *)
Definition hamiltonian_dicycle (D : diGraph) (c : seq D) : bool := dicycle c && (size c == #|D|).

(** The directed cycle [c] is induced: the arcs between its vertices are those of [c]. *)
Definition induced_dicycle (D : diGraph) (c : seq D) : Prop :=
  dicycle c /\ {in c &, forall u v : D, u -- v -> next c u = v}.

(** The number of directed cycles of [D], given by their sets of arcs (they have at most [#|D|]
    vertices). *)
Definition dicycle_count (D : diGraph) : nat :=
  #|[set A : {set D * D} | [exists k : 'I_#|D|.+1, exists c : k.-tuple D,
       dicycle c && (A == dicycle_arcs c)]]|.

(** The directed girth of [D] is larger than [r]. *)
Definition digirth_gt (D : diGraph) (r : nat) : Prop :=
  forall c : seq D, dicycle c -> (r < size c)%N.

(** [Q] is a partition of the vertices into directed paths ([(x, s)] stands for [x :: s]). *)
Definition dipath_partition (D : diGraph) (Q : seq (D * seq D)) : bool :=
  [&& all (fun p => dipath p.1 p.2) Q,
      [forall v : D, has (fun p => v \in p.1 :: p.2) Q] &
      [forall v : D, count (fun p => v \in p.1 :: p.2) Q <= 1]].

(** The [k]-norm of a family of paths: the sum of min(k, number of vertices). *)
Definition dipath_knorm (D : diGraph) (k : nat) (Q : seq (D * seq D)) : nat :=
  \sum_(p <- Q) minn k (size (p.1 :: p.2)).

(** ** Strong connectivity *)

(** [D] is strongly connected. *)
Definition strongly_connected (D : diGraph) : bool :=
  [forall x : D, forall y : D, connect (--) x y].

(** [D] is [k]-strong: it has more than [k] vertices, and it remains strongly connected when
    fewer than [k] vertices are deleted. *)
Definition kstrong (D : diGraph) (k : nat) : bool :=
  (k < #|D|) && [forall S : {set D}, (#|S| < k) ==> strongly_connected (induced (~: S))].

(** [D] is [k]-arc-strong: at least [k] arcs leave each nonempty proper set of vertices (always
    true if [D] has at most one vertex). *)
Definition arc_strong (D : diGraph) (k : nat) : bool :=
  [forall B : {set D}, ((B != set0) && (B != [set: D])) ==> (k <= #|outcut B|)].

(** The arcs of [A] form a strongly connected spanning subdigraph of [D]. *)
Definition spanning_strong (D : diGraph) (A : {set D * D}) : Prop :=
  A \subset arcs D /\ strongly_connected (digraph_of_arcs A).

(** Strong arc decomposition: the arcs of [D] can be partitioned into two strongly connected
    spanning subdigraphs. *)
Definition strong_arc_decomposition (D : diGraph) : Prop :=
  exists A1 A2 : {set D * D},
    [/\ [disjoint A1 & A2], A1 :|: A2 = arcs D, spanning_strong A1 & spanning_strong A2].

(** [B] is the source side of a dicut: it is nonempty and proper, and no arc enters it
    (the dicut is then [outcut B]). *)
Definition dicut_side (D : diGraph) (B : {set D}) : bool :=
  [&& B != set0, B != [set: D] & outcut (~: B) == set0].

(** The arc set [F] is a dijoin: it meets all the dicuts of [D]. *)
Definition dijoin (D : diGraph) (F : {set D * D}) : bool :=
  (F \subset arcs D) && [forall B : {set D}, dicut_side B ==> ~~ [disjoint F & outcut B]].

(** ** Acyclic digraphs, dichromatic number *)

(** [D] has no directed cycle: no edge [u -- v] such that [v] reaches [u]
    (a loop or a digon is a directed cycle). *)
Definition acyclic (D : diGraph) : bool :=
  [forall u : D, forall v : D, (u -- v) ==> ~~ connect (--) v u].

(** The dichromatic number of [D] is at most [k]: the vertices can be coloured with [k]
    colours so that each colour class induces an acyclic digraph. *)
Definition dicolorable (D : diGraph) (k : nat) : Prop :=
  exists col : D -> 'I_k, forall i : 'I_k, acyclic (induced [set v | col v == i]).

(** [F] is the arc set of a spanning out-branching rooted at [r]. *)
Definition out_branching (D : diGraph) (F : {set D * D}) (r : D) : bool :=
  let B := digraph_of_arcs F in
  [&& F \subset arcs D, @indeg B r == 0,
      [forall v : D, (v != r) ==> (@indeg B v == 1)] & acyclic B].

(** [F] is the arc set of a spanning in-branching rooted at [r]. *)
Definition in_branching (D : diGraph) (F : {set D * D}) (r : D) : bool :=
  let B := digraph_of_arcs F in
  [&& F \subset arcs D, @outdeg B r == 0,
      [forall v : D, (v != r) ==> (@outdeg B v == 1)] & acyclic B].

(** The minimum size of a set of arcs that meets all directed cycles. *)
Definition feedback_arc_number (D : diGraph) : nat :=
  #|[arg min_(F < [set: D * D] | acyclic (del_arcs F)) #|F|]|.

(** The maximum size of a set inducing an acyclic digraph. *)
Definition acyclic_number (D : diGraph) : nat :=
  \max_(S : {set D} | acyclic (induced S)) #|S|.

(** The dichromatic number, i.e., the least [k] such that the vertices can be coloured with [k]
    colours so that each colour class induces an acyclic digraph. *)
Definition dichromatic_number (D : diGraph) : nat :=
  \big[minn/#|D|]_(k < #|D|.+1 |
     [exists col : {ffun D -> 'I_k}, [forall i : 'I_k, acyclic (induced [set v | col v == i])]])
     (k : nat).

(** The digraphs of the class [C] have a bounded dichromatic number. *)
Definition dichromatic_bounded (C : diGraph -> Prop) : Prop :=
  exists B : nat, forall D : diGraph, C D -> dicolorable D B.

(** ** Subdigraphs and subdivisions *)

(** [D] contains a (not necessarily induced) copy of [H]. *)
Definition subdigraph (H D : diGraph) : Prop :=
  exists f : H -> D, injective f /\ forall u v : H, u -- v -> f u -- f v.

(** [D] contains a subdivision of [F]: distinct branch vertices, and, for each arc of [F], a
    directed path between the corresponding branch vertices; the interiors of these paths are
    pairwise disjoint and contain no branch vertex. *)
Definition contains_disubdivision (F D : diGraph) : Prop :=
  exists branch : F -> D,
    injective branch /\
    exists paths : F -> F -> seq D,
      (forall u v : F, u -- v ->
        [/\ (0 < size (paths u v))%N,
            upath (branch u) (branch v) (paths u v)
          & [disjoint seq_interior (branch u) (branch v) (branch u :: paths u v)
             & [set y | [exists x : F, branch x == y]]]]) /\
      (forall u v x y : F, u -- v -> x -- y ->
        ((u != x) || (v != y)) ->
        [disjoint seq_interior (branch u) (branch v) (branch u :: paths u v)
         & seq_interior (branch x) (branch y) (branch x :: paths x y)]).

(** [F] is δ⁺-maderian: the digraphs of large minimum out-degree contain a subdivision of [F]. *)
Definition delta_plus_maderian (F : diGraph) : Prop :=
  exists m : nat, forall D : diGraph, (0 < #|D|)%N ->
    min_outdeg_ge D m -> contains_disubdivision F D.

(** [F] is avoidable: for some function [d], each loopless digraph of minimum out-degree at least
    [d k] contains a digraph of minimum out-degree at least [k] that contains no copy of [F]. *)
Definition avoidable (F : diGraph) : Prop :=
  exists d : nat -> nat,
    forall (k : nat) (D : diGraph),
      irreflexive (@edge_rel D) -> 0 < #|D| -> min_outdeg_ge D (d k) ->
      exists H : diGraph,
        [/\ 0 < #|H|, subdigraph H D, min_outdeg_ge H k & ~ subdigraph F H].

(** ** Colourings *)

(** [D] has an oriented [k]-colouring: a homomorphism to a tournament on [k] vertices. *)
Definition oriented_colorable (D : diGraph) (k : nat) : Prop :=
  exists T : diGraph, [/\ tournament T, #|T| = k & homs_to D T].

(** The out-neighbours of [v] with the colour of [v]. *)
Definition same_color_outneigh (D : diGraph) (C : eqType) (col : D -> C) (v : D) : {set D} :=
  [set w in N(v) | col w == col v].

(** [1/k]-majority colouring: each vertex has the colour of at most [1/k] of its
    out-neighbours.  The majority colourings are those with [k = 2]. *)
Definition majority_coloring (D : diGraph) (C : eqType) (k : nat) (col : D -> C) : bool :=
  [forall v : D, k * #|same_color_outneigh col v| <= outdeg v].

(** [D] is majority [c]-choosable: it has a majority colouring from all lists of size at least
    [c]. *)
Definition majority_choosable (D : diGraph) (c : nat) : Prop :=
  forall (C : finType) (L : D -> {set C}),
    (forall v : D, c <= #|L v|) ->
    exists col : D -> C, (forall v : D, col v \in L v) /\ majority_coloring 2 col.

(** There is a monochromatic directed path from [v] to [w], for the arc-colouring [c]
    ([c] matters only on arcs). *)
Definition mono_reach (D : diGraph) (C : finType) (c : D -> D -> C) (v w : D) : bool :=
  [exists i : C, connect (fun x y : D => (x -- y) && (c x y == i)) v w].

(** ** Independence and domination *)

(** There is no arc inside [S]. *)
Definition arc_free (D : diGraph) (S : {set D}) : bool :=
  [forall u in S, [forall v in S, ~~ (u -- v)]].

(** Independence number. *)
Definition digraph_alpha (D : diGraph) : nat := \max_(S : {set D} | arc_free S) #|S|.

(** [X] dominates [D]: each vertex is in [X] or has an in-neighbour in [X]. *)
Definition out_dominating (D : diGraph) (X : {set D}) : bool :=
  [forall v : D, v \in NS[X]].

(** Domination number. *)
Definition out_domination_number (D : diGraph) : nat :=
  #|[arg min_(X < [set: D] | out_dominating X) #|X|]|.

(** Quasi-kernel, or 2-kernel: an independent set from which each vertex is reached by a directed
    path of length at most 2. *)
Definition quasi_kernel (D : diGraph) (K : {set D}) : Prop :=
  arc_free K /\ forall v : D, v \in NS[NS[K]].

(** ** Automorphisms *)

(** The automorphisms of [D]. *)
Definition automorphisms (D : diGraph) : {set {perm D}} :=
  [set p : {perm D} | [forall u : D, [forall v : D, (p u -- p v) == (u -- v)]]].

(** [D] is vertex-transitive. *)
Definition vertex_transitive (D : diGraph) : bool :=
  [forall u : D, [forall v : D, [exists p : {perm D}, (p \in automorphisms D) && (p u == v)]]].

(** ** Vertex orderings, backedge graphs, clique number

A linear order on the vertices is given by a permutation, composed with the canonical
enumeration. *)

(** [u] is before [v] in the order given by [p]. *)
Definition perm_lt (V : finType) (p : {perm V}) (u v : V) : bool :=
  enum_rank (p u) < enum_rank (p v).

Lemma perm_lt_irrefl (V : finType) (p : {perm V}) : irreflexive (perm_lt p).
Proof. by move=> u; rewrite /perm_lt ltnn. Qed.

(** There is an arc between [u] and [v] that goes backward in the order given by [p]. *)
Definition backedge_rel (D : diGraph) (p : {perm D}) : rel D :=
  [rel u v | perm_lt p u v && (v -- u) || perm_lt p v u && (u -- v)].

Lemma backedge_sym (D : diGraph) (p : {perm D}) : symmetric (backedge_rel p).
Proof. by move=> u v; rewrite /backedge_rel /= orbC. Qed.

Lemma backedge_irrefl (D : diGraph) (p : {perm D}) : irreflexive (backedge_rel p).
Proof. by move=> u; rewrite /backedge_rel /= perm_lt_irrefl. Qed.

(** The backedge graph of [D] in the order given by [p]. *)
Definition backedge_graph (D : diGraph) (p : {perm D}) : sgraph :=
  SGraph (backedge_sym p) (backedge_irrefl p).

(** The clique number of the digraph [D]: the minimum clique number of a backedge graph. *)
Definition diclique_number (D : diGraph) : nat :=
  ω([set: backedge_graph [arg min_(p < (1%g : {perm D})) ω([set: backedge_graph p])]]).

(** The dichromatic number is bounded by a function of the clique number in the class [C]. *)
Definition dichi_bounded (C : diGraph -> Prop) : Prop :=
  exists f : nat -> nat, forall D : diGraph, C D ->
    (dichromatic_number D <= f (diclique_number D))%N.

(** The dichromatic number is bounded by a polynomial in the clique number in the class [C]. *)
Definition poly_dichi_bounded (C : diGraph -> Prop) : Prop :=
  exists c d : nat, forall D : diGraph, C D ->
    (dichromatic_number D <= c * diclique_number D ^ d)%N.

(** ** Classes of digraphs (sets of digraphs) *)

(** The class [C] is closed under induced subdigraphs. *)
Definition digraph_induced_closed (C : diGraph -> Prop) : Prop :=
  forall (D : diGraph) (S : {set D}), C D -> C (induced S).

(** The closure of the class [C] under substitution. *)
Inductive subst_closure (C : diGraph -> Prop) : diGraph -> Prop :=
| subst_closure_base (D : diGraph) : C D -> subst_closure C D
| subst_closure_step (D1 : diGraph) (u : D1) (D2 : diGraph) :
    subst_closure C D1 -> subst_closure C D2 -> subst_closure C (digraph_subst u D2).

(** Heroes (Berger et al., 2013): the tournaments built from a single vertex by the operations
    H1 => H2, Δ(H,TT_k,TT_1) and Δ(TT_k,H,TT_1), where TT_k is the transitive tournament on [k]
    vertices. *)
Inductive hero : diGraph -> Prop :=
| hero_K1 : hero (transitive_tournament 1)
| hero_join (H1 H2 : diGraph) : hero H1 -> hero H2 -> hero (digraph_join H1 H2)
| hero_c3L (H : diGraph) (k : nat) :
    hero H -> hero (c3_subst H (transitive_tournament k) (transitive_tournament 1))
| hero_c3R (H : diGraph) (k : nat) :
    hero H -> hero (c3_subst (transitive_tournament k) H (transitive_tournament 1)).

(** The strong Erdős-Hajnal property of the tournament [H]: each [H]-free tournament [G] with at
    least two vertices has disjoint sets [A], [B] of linear size with all arcs from [A] to [B]. *)
Definition strong_EH_tournament (H : diGraph) : Prop :=
  exists q : nat, 1 <= q /\
    forall G : diGraph, tournament G -> ~ inhabited (H ⇀ G) -> 1 < #|G| ->
      exists A B : {set G}, [/\ [disjoint A & B], (forall a b, a \in A -> b \in B -> a -- b),
        #|G| <= q * #|A| & #|G| <= q * #|B|].

(** ** Unavoidable digraphs *)

(** Each tournament on [N] vertices contains [D]. *)
Definition tournament_unavoidable (D : diGraph) (N : nat) : Prop :=
  forall T : diGraph, tournament T -> #|T| = N -> subdigraph D T.

(** [N] is the least number such that each tournament on [N] vertices contains [D]. *)
Definition unavoidability_number (D : diGraph) (N : nat) : Prop :=
  tournament_unavoidable D N /\ (forall M : nat, M < N -> ~ tournament_unavoidable D M).

(** The unavoidability number is at most linear in the number of vertices in the class [C]
    (digraphs without unavoidability number are ignored). *)
Definition linearly_unavoidable (C : diGraph -> Prop) : Prop :=
  exists c : nat, forall (D : diGraph) (N : nat),
    C D -> unavoidability_number D N -> (N <= c * #|D|)%N.

(** The acyclic digraph [D] is a [k]-extension of [A]: the deletion of some [k] vertices gives
    [A]. *)
Definition k_extension (k : nat) (A D : diGraph) : Prop :=
  acyclic D /\ exists S : {set D}, #|S| = k /\ inhabited (induced (~: S) ≃ A).

(** * Properties *)

(** ** Acyclic digraphs *)

(** [acyclic] is the absence of directed cycles (as sequences of vertices). *)
Lemma acyclicP (D : diGraph) :
  reflect (forall c : seq D, c != [::] -> ~~ cycle (--) c) (acyclic D).
Proof.
apply: (iffP forallP) => [ac [//|u c] _|nc u].
- apply/negP; rewrite /= rcons_path => /andP[pc lu].
  have /forallP/(_ u)/implyP/(_ lu)/negP := ac (last u c).
  by apply; apply/connectP; exists c.
- apply/forallP => v; apply/implyP => uv; apply/negP => /connectP[p pp lp].
  have /negP := nc (v :: p) isT; apply.
  by rewrite /= rcons_path pp -lp.
Qed.

(** A digraph is acyclic iff it has a numbering that increases along the edges
    (a topological order). *)
Lemma acyclic_rankP (D : diGraph) :
  reflect (exists phi : D -> nat, forall u v, u -- v -> phi u < phi v) (acyclic D).
Proof.
apply: (iffP forallP) => [ac|[phi inc] u].
- exists (fun v => #|[set w | connect (--) w v]|) => u v uv.
  apply/proper_card/properP; split.
    by apply/subsetP => w; rewrite !inE => /connect_trans; apply; apply: connect1.
  exists v; rewrite !inE ?connect0 //.
  by have /forallP/(_ v)/implyP/(_ uv) := ac u.
- apply/forallP => v; apply/implyP => uv; apply/negP => /connectP[p pp lp].
  suff: phi v <= phi u by rewrite leqNgt inc.
  rewrite lp; elim: p v pp {uv lp} => //= w p IH v /andP[vw pp].
  exact: leq_trans (ltnW (inc _ _ vw)) (IH _ pp).
Qed.

(** The subdigraph induced by [A] is acyclic iff [A] has a numbering that increases along the
    edges. *)
Lemma acyclic_inducedP (D : diGraph) (A : {set D}) :
  reflect (exists phi : D -> nat, {in A &, forall u v, u -- v -> phi u < phi v})
          (acyclic (induced A)).
Proof.
apply: (iffP (acyclic_rankP _)) => -[phi inc]; last first.
  by exists (fun u => phi (val u)) => u v; apply: inc; apply: valP.
exists (fun u => if insub u is Some u' then phi u' else 0) => u v uA vA uv.
by rewrite (insubT (mem A) uA) (insubT (mem A) vA); apply: inc.
Qed.

(** ** Vertex orderings, clique number *)

(** Each injective numbering is realized, as an order, by a permutation. *)
Lemma perm_lt_ex (V : finType) (f : V -> nat) : injective f ->
  exists p : {perm V}, forall u v, perm_lt p u v = (f u < f v).
Proof.
move=> f_inj; pose below u := [set w | f w < f u].
have rk_lt u : #|below u| < #|V|.
  by rewrite -cardsT; apply/proper_card/properP; split=> //; exists u; rewrite !inE ?ltnn.
have mono u v : f u < f v -> #|below u| < #|below v|.
  move=> uv; apply/proper_card/properP; split; last by exists u; rewrite !inE ?ltnn.
  by apply/subsetP => w; rewrite !inE => wu; apply: ltn_trans uv.
pose g u : V := enum_val (Ordinal (rk_lt u)).
have g_inj : injective g.
  move=> u v /enum_val_inj/(congr1 val) /= e; apply: f_inj.
  by case: (ltngtP (f u) (f v)) => // /mono; rewrite e ltnn.
exists (perm g_inj) => u v; rewrite /perm_lt !permE !enum_valK /=.
case: (ltngtP (f u) (f v)) => [/mono //|/mono/ltnW|/f_inj->]; last by rewrite ltnn.
by rewrite leqNgt => /negbTE.
Qed.

(** A clique of a backedge graph is a set on which all arcs are backward. *)
Lemma backedge_cliqueP (D : diGraph) (p : {perm D}) (K : {set D}) :
  reflect {in K &, forall u v, perm_lt p u v -> v -- u}
          (cliqueb (K : {set backedge_graph p})).
Proof.
apply: (iffP (@cliqueP (backedge_graph p) K)) => cl u v uK vK.
- move=> uv; have uDv : u != v by apply: contraTneq uv => ->; rewrite perm_lt_irrefl.
  have /orP[/andP[]//|/andP[vu _]] := cl u v uK vK uDv.
  by have := ltn_trans uv vu; rewrite ltnn.
- move=> uDv; have : perm_lt p u v || perm_lt p v u.
    by rewrite /perm_lt -neq_ltn val_eqE (inj_eq enum_rank_inj) (inj_eq perm_inj).
  by case/orP=> h; apply/orP; [left|right]; rewrite h cl.
Qed.

(** The clique number is the minimum, over the vertex orders given by injective numberings, of
    the maximum size of a set on which all arcs are backward. *)
Lemma diclique_number_leP (D : diGraph) (k : nat) :
  diclique_number D <= k <->
  exists f : D -> nat, injective f /\
    forall K : {set D}, {in K &, forall u v, f u < f v -> v -- u} -> #|K| <= k.
Proof.
rewrite /diclique_number; case: arg_minnP => //= p _ p_min; split=> [le_k|[f [f_inj le_k]]].
- exists (fun u => val (enum_rank (p u))); split=> [u v /val_inj/enum_rank_inj/perm_inj //|K back].
  by apply: leq_trans le_k; apply: clique_bound; rewrite inE subsetT; apply/backedge_cliqueP.
- have [q qE] := perm_lt_ex f_inj; apply: leq_trans (p_min q isT) _; case: omegaP => K Kmax.
  apply: le_k => u v uK vK; rewrite -qE; apply/backedge_cliqueP: uK vK.
  by have := maxcliquesW Kmax; rewrite inE => /andP[].
Qed.

(** ** Degree sums *)

(** The sum of the outdegrees is the number of edges. *)
Lemma sum_outdeg (D : diGraph) : \sum_(v : D) outdeg v = num_edges D.
Proof.
rewrite /outdeg /num_edges -sum1_card; under eq_bigr do rewrite -sum1_card.
by rewrite pair_big_dep; apply: eq_bigl => -[u v] /=; rewrite !inE.
Qed.

(** The sum of the indegrees is the number of edges. *)
Lemma sum_indeg (D : diGraph) : \sum_(v : D) indeg v = num_edges D.
Proof.
rewrite /indeg /num_edges -sum1_card; under eq_bigr do rewrite -sum1_card.
rewrite (exchange_big_dep xpredT) // pair_big_dep.
by apply: eq_bigl => -[u v] /=; rewrite !inE.
Qed.

Lemma num_edges_digraph_of_arcs (T : finType) (A : {set T * T}) :
  num_edges (digraph_of_arcs A) = #|A|.
Proof. by apply: eq_card => -[]. Qed.

(** ** Subdigraphs and unavoidability *)

(** [subdigraph] is transitive. *)
Lemma subdigraph_trans (F H D : diGraph) : subdigraph F H -> subdigraph H D -> subdigraph F D.
Proof.
move=> [f [f_inj f_arc]] [g [g_inj g_arc]]; exists (g \o f); split; first exact: inj_comp.
by move=> u v uv; apply/g_arc/f_arc.
Qed.

(** An induced subdigraph is a subdigraph. *)
Lemma subdigraph_induced (D : diGraph) (S : {set D}) : subdigraph (induced S) D.
Proof. by exists val; split=> //; exact: val_inj. Qed.

(** A digraph is a subdigraph of the digraphs isomorphic to it. *)
Lemma subdigraph_diso (H D : diGraph) : H ≃ D -> subdigraph H D.
Proof.
move=> i; exists (bij.bij_fwd i); split=> [|u v]; first exact: bij.bij_injective.
by rewrite edge_diso.
Qed.

(** A subdigraph of an [N]-unavoidable digraph is [N]-unavoidable. *)
Lemma tournament_unavoidable_sub (H D : diGraph) (N : nat) :
  subdigraph H D -> tournament_unavoidable D N -> tournament_unavoidable H N.
Proof. by move=> HD uD T tT cT; exact: subdigraph_trans HD (uD T tT cT). Qed.

(** The unavoidability number is at most each unavoidable order. *)
Lemma unavoidability_number_le (D : diGraph) (N M : nat) :
  unavoidability_number D N -> tournament_unavoidable D M -> N <= M.
Proof. by move=> [_ minN] uM; rewrite leqNgt; apply/negP => /minN. Qed.

(** An [N]-unavoidable digraph has an unavoidability number.  Unavoidability is not decided
    here, so the number is only shown not to be absent: it can be assumed in the proof of a
    boolean statement. *)
Lemma unavoidability_number_elim (D : diGraph) (N : nat) (b : bool) :
  tournament_unavoidable D N -> (forall M, unavoidability_number D M -> b) -> b.
Proof.
case: b => // uN nb; exfalso; elim/ltn_ind: N uN => N IH uN.
by have := nb N (conj uN IH).
Qed.

(** A copy of a loopless digraph [F] is a subdivision of [F] whose paths have length one. *)
Lemma subdigraph_disubdivision (F D : diGraph) :
  irreflexive (@edge_rel F) -> subdigraph F D -> contains_disubdivision F D.
Proof.
move=> irr [f [f_inj f_arc]]; exists f; split=> //; exists (fun _ v => [:: f v]).
have int0 u v : seq_interior (f u) (f v) [:: f u; f v] = set0.
  by apply/setP => x; rewrite !inE; case: eqP; case: eqP.
split=> [u v uv|u v x y _ _ _]; rewrite !int0 -!setI_eq0 !set0I ?eqxx //; split=> //.
rewrite /upath /pathp /= f_arc // !inE (inj_eq f_inj) eqxx !andbT.
by apply: contraTneq uv => ->; rewrite irr.
Qed.

(** ** Acyclic digraphs and subdivisions *)

(** An oriented digraph whose underlying graph is a forest is acyclic. *)
Lemma oriented_forest_acyclic (D : diGraph) :
  oriented D -> is_forest [set: underlying D] -> acyclic D.
Proof.
move=> or forest; apply/forallP => u; apply/forallP => v; apply/implyP => uv.
apply/negP => /upathP[p /and3P[uq pth /eqP lst]]; subst u.
have sub : subrel (@edge_rel D) (@edge_rel (underlying D)).
  move=> x y xy; rewrite /edge_rel /= xy andbT; apply: contraTneq xy => ->.
  by apply/negP => yy; have := or y y yy; rewrite yy.
have upth : path (@edge_rel (underlying D)) v p := sub_path sub pth.
have irr : irred (Path_of_path upth) by rewrite irredE nodesE.
have vu : @edge_rel (underlying D) v (last v p) by rewrite sg_sym; apply: sub.
have /(congr1 val) /= pE := forestT_unique forest irr (sgraph.irred_edge vu).
by move: pth uv; rewrite pE /= andbT => /or /negP.
Qed.

(** An acyclic digraph is a subdigraph of the transitive tournament on its vertices (it has a
    topological order). *)
Lemma acyclic_subdigraph_transitive_tournament (D : diGraph) :
  acyclic D -> subdigraph D (transitive_tournament #|D|).
Proof.
move=> /acyclic_rankP[phi inc]; pose f v := phi v * #|D| + enum_rank v.
have f_inj : injective f.
  move=> u v /(congr1 (modn^~ #|D|)); rewrite !modnMDl !modn_small //.
  by move/val_inj/enum_rank_inj.
have [p pE] := perm_lt_ex f_inj.
exists (fun v => enum_rank (p v)); split=> [u v /enum_rank_inj/perm_inj //|u v uv].
rewrite [_ -- _]pE /f; apply: (@leq_trans ((phi u).+1 * #|D|)).
  by rewrite mulSnr ltn_add2l.
by apply: leq_trans (leq_addr _ _); rewrite leq_mul2r inc ?orbT.
Qed.

(** A digraph that contains a subdivision of [G] contains a subdivision of each subdigraph of
    [G]. *)
Lemma disubdivision_subdigraph (F G D : diGraph) :
  subdigraph F G -> contains_disubdivision G D -> contains_disubdivision F D.
Proof.
move=> [e [e_inj e_arc]] [b [b_inj [paths [pth disj]]]].
exists (b \o e); split; first exact: inj_comp.
exists (fun u v => paths (e u) (e v)); split=> [u v uv|u v x y uv xy ne].
  have [h1 h2 h3] := pth _ _ (e_arc _ _ uv); split=> //.
  apply: disjointWr h3; apply/subsetP => z; rewrite !inE => /existsP[x xz].
  by apply/existsP; exists (e x).
by apply: disj; rewrite ?e_arc // !(inj_eq e_inj).
Qed.

(** ** Branchings *)

(** The arcs of [digraph_of_arcs A] are the elements of [A]. *)
Lemma edge_digraph_of_arcs (T : finType) (A : {set T * T}) (x y : T) :
  @edge_rel (digraph_of_arcs A) x y = ((x, y) \in A).
Proof. by []. Qed.

(** If every element is reachable from [r], each [x != r] has a predecessor [p x] whose distance
    [h] from [r] (the length of a shortest walk) is smaller. *)
Lemma shortest_walk_parents (T : finType) (e : rel T) (r : T) :
  (forall x, connect e r x) ->
  exists (p : T -> T) (h : T -> nat), forall x, x != r -> e (p x) x /\ h (p x) < h x.
Proof.
move=> conn; pose P x n := [exists t : n.-tuple T, path e r t && (last r t == x)].
have PP s : path e r s -> P (last r s) (size s).
  by move=> ps; apply/existsP; exists (in_tuple s); rewrite ps eqxx.
have exP x : exists n, P x n by have /connectP[s ps ->] := conn x; exists (size s); apply: PP.
pose h x := ex_minn (exP x).
have step x : exists y, x != r -> e y x && (h y < h x).
  case: (eqVneq x r) => [_ | xr]; first by exists r.
  rewrite {2}/h; case: (ex_minnP (exP x)) => n /existsP[t /andP[pt /eqP lt]] _.
  move: (size_tuple t) pt lt xr; case/lastP: (tval t) => [/= _ _ -> | s y <-].
    by rewrite eqxx.
  rewrite rcons_path last_rcons size_rcons => /andP[ps ey] <- _; exists (last r s) => _.
  by rewrite ey ltnS /h; case: ex_minnP => m _; apply; apply: PP.
have [p hp] := fin_all_exists step.
by exists p, h => x /hp /andP[].
Qed.

(** A strongly connected spanning subdigraph contains an out-branching rooted at any vertex:
    the last arcs of shortest walks from the root. *)
Lemma spanning_strong_out_branching (D : diGraph) (A : {set D * D}) (r : D) :
  spanning_strong A -> exists2 F : {set D * D}, F \subset A & out_branching F r.
Proof.
case=> Asub /forallP/(_ r)/forallP/shortest_walk_parents[p [h ph]].
pose F := [set a : D * D | (a.1 == p a.2) && (a.2 != r)].
have FA : F \subset A by apply/subsetP => -[a b]; rewrite inE /= => /andP[/eqP-> /ph[]].
exists F => //; apply/and4P; split.
- exact: subset_trans Asub.
- rewrite cards_eq0; apply/eqP/setP => y.
  by rewrite !inE edge_digraph_of_arcs inE eqxx andbF.
- apply/forallP => x; apply/implyP => xr.
  rewrite -(cards1 (p x)); apply/eqP/eq_card => y.
  by rewrite !inE edge_digraph_of_arcs inE xr andbT.
- apply/acyclic_rankP; exists h => a b.
  by rewrite edge_digraph_of_arcs inE /= => /andP[/eqP-> /ph[]].
Qed.

(** A strongly connected spanning subdigraph contains an in-branching rooted at any vertex:
    the first arcs of shortest walks to the root. *)
Lemma spanning_strong_in_branching (D : diGraph) (A : {set D * D}) (r : D) :
  spanning_strong A -> exists2 F : {set D * D}, F \subset A & in_branching F r.
Proof.
case=> Asub /forallP conn.
have /shortest_walk_parents[p [h ph]] : forall x, connect [rel x y | (y, x) \in A] r x.
  by move=> x; rewrite connect_rev; apply/(forallP (conn x)).
pose F := [set a : D * D | (a.2 == p a.1) && (a.1 != r)].
have FA : F \subset A by apply/subsetP => -[a b]; rewrite inE /= => /andP[/eqP-> /ph[]].
exists F => //; apply/and4P; split.
- exact: subset_trans Asub.
- rewrite cards_eq0; apply/eqP/setP => y.
  by rewrite !inE edge_digraph_of_arcs inE eqxx andbF.
- apply/forallP => x; apply/implyP => xr.
  rewrite -(cards1 (p x)); apply/eqP/eq_card => y.
  by rewrite !inE edge_digraph_of_arcs inE xr andbT.
- apply/acyclic_rankP; exists (fun x => \max_y h y - h x) => a b.
  rewrite edge_digraph_of_arcs inE /= => /andP[/eqP-> /ph[_ hb]].
  exact: ltn_sub2l (leq_trans hb (leq_bigmax a)) hb.
Qed.

(** ** Out-neighbourhoods of sets *)

Section NS.
Variable D : diGraph.
Implicit Types (S T : {set D}).

Lemma in_NS S y : (y \in NS(S)) = [exists x in S, x -- y].
Proof.
apply/bigcupP/existsP => [[x xS]|[x /andP[xS xy]]]; last by exists x; rewrite ?in_opn.
by rewrite in_opn => xy; exists x; rewrite xS.
Qed.

Lemma NS_sub S T : S \subset T -> NS(S) \subset NS(T).
Proof.
move=> ST; apply/subsetP => y; rewrite !in_NS => /existsP[x /andP[xS xy]].
by apply/existsP; exists x; rewrite (subsetP ST).
Qed.

Lemma NSU S T : NS(S :|: T) = NS(S) :|: NS(T).
Proof.
apply/setP => y; rewrite in_setU !in_NS; apply/existsP/orP => [[x /andP[]]|].
- by rewrite in_setU => /orP[] xS xy; [left|right]; apply/existsP; exists x; rewrite xS.
- by case=> /existsP[x /andP[xS xy]]; exists x; rewrite in_setU xS ?orbT.
Qed.

(** The second out-neighbours of [v]: the ends of the walks of length two from [v] that are
    neither [v] nor out-neighbours of [v]. *)
Lemma in_second (v x : D) :
  (x \in second_outneigh v) = [&& x != v, ~~ (v -- x) & [exists u, (v -- u) && (u -- x)]].
Proof.
rewrite /second_outneigh !inE negb_or -andbA in_NS; congr [&& _, _ & _].
by apply/existsP/existsP => -[u]; rewrite ?in_opn => h; exists u; rewrite ?in_opn.
Qed.

(** Counting a set of vertices of an induced subdigraph in [D]. *)
Lemma card_induced (S : {set D}) (A : {set induced S}) (B : {set D}) :
  B \subset S -> (forall x : induced S, (x \in A) = (val x \in B)) -> #|A| = #|B|.
Proof.
move=> BS AB; rewrite -(card_imset _ val_inj); apply: eq_card => y.
apply/imsetP/idP => [[x xA ->]|yB]; first by rewrite -AB.
by exists (Sub y (subsetP BS y yB)); rewrite ?AB SubK.
Qed.

End NS.

(** ** Oriented digraphs, deletion of arcs, blow-up by transitive tournaments *)

Lemma oriented_loopless (D : diGraph) : oriented D -> irreflexive (@edge_rel D).
Proof. by move=> oD x; apply/negP => xx; have := oD x x xx; rewrite xx. Qed.

Lemma digraph_subst_oriented (D : diGraph) (u : D) (G : diGraph) :
  oriented D -> oriented G -> oriented (digraph_subst u G).
Proof. by move=> oD oG [x|x] [y|y] /=; [apply: oD | apply: oD | apply: oD | apply: oG]. Qed.

Lemma oriented_del_arcs (D : diGraph) (F : {set D * D}) : oriented D -> oriented (del_arcs F).
Proof. by move=> oD x y /andP[/oD yx _]; apply/nandP; left. Qed.

Lemma num_edges_del_arcs (D : diGraph) (F : {set D * D}) :
  [exists a in F, a.1 -- a.2] -> num_edges (del_arcs F) < num_edges D.
Proof.
case/exists_inP => a aF aE; apply: proper_card; apply/properP; split.
  by apply/subsetP => -[x y] /andP[].
by exists a; case: a aF aE => // x y aF _; rewrite inE /edge_rel /= aF andbF.
Qed.

Lemma tt_edgeE (D : diGraph) m (x y : tt_blowup D m) :
  (x -- y) = (x.1 -- y.1) || ((x.1 == y.1) && (x.2 < y.2)).
Proof. by []. Qed.

Lemma tt_blowup_oriented (D : diGraph) m : oriented D -> oriented (tt_blowup D m).
Proof.
move=> oD [u a] [v b]; have loop (w : D) : ~~ (w -- w).
  by apply/negP => ww; move: (oD _ _ ww); rewrite ww.
rewrite !tt_edgeE /= negb_or negb_and => /orP[uv|/andP[/eqP<- ab]].
  by rewrite oD //=; case: eqP uv => [->|//]; rewrite (negbTE (loop u)).
by rewrite loop eqxx /= -leqNgt ltnW.
Qed.

(** ** Dicolourings

A colouring is a dicolouring when no directed cycle is monochromatic, that is, when a single
numbering of the vertices increases along the arcs whose ends have the same colour ([dicoloring],
with colours in any type).  [dicolorableP] relates it to [dicolorable]. *)

Definition dicoloring (D : diGraph) (T : Type) (col : D -> T) : Prop :=
  exists phi : D -> nat, forall u v, u -- v -> col u = col v -> phi u < phi v.

(** A dicolouring pulls back along an arc-preserving map, also when colours are merged. *)
Lemma dicoloring_pullback (D1 D2 : diGraph) (h : D1 -> D2) T1 T2 (col1 : D1 -> T1)
    (col2 : D2 -> T2) :
  (forall x y, x -- y -> h x -- h y) -> (forall x y, col1 x = col1 y -> col2 (h x) = col2 (h y)) ->
  dicoloring col2 -> dicoloring col1.
Proof.
by move=> hom eq_col [phi inc]; exists (phi \o h) => u v uv /eq_col; apply/inc/hom.
Qed.

(** A dicolouring stays one when colours are merged. *)
Lemma dicoloring_merge (D : diGraph) T1 T2 (col1 : D -> T1) (col2 : D -> T2) :
  (forall x y, col1 x = col1 y -> col2 x = col2 y) -> dicoloring col2 -> dicoloring col1.
Proof. by move=> eq_col [phi inc]; exists phi => u v uv /eq_col; apply: inc. Qed.

Section Dicoloring.
Variable D : diGraph.

Lemma dicolorableP k : dicolorable D k <-> exists col : D -> 'I_k, dicoloring col.
Proof.
split=> [[col acyc]|[col [phi inc]]]; last first.
  exists col => i; apply/acyclic_inducedP; exists phi => u v.
  by rewrite !inE => /eqP cu /eqP cv uv; apply: inc; rewrite // cu cv.
have /fin_all_exists[phi phiP] : forall i, exists phi : D -> nat,
    {in [set v | col v == i] &, forall u v, u -- v -> phi u < phi v}.
  by move=> i; apply/acyclic_inducedP.
exists col, (fun v => phi (col v) v) => u v uv cuv.
by rewrite -cuv; apply: (phiP (col u)); rewrite ?inE ?cuv.
Qed.

Lemma dicolorable_mono j k : dicolorable D j -> j <= k -> dicolorable D k.
Proof.
move=> /dicolorableP[col dcol] le_jk; apply/dicolorableP; exists (widen_ord le_jk \o col).
by apply: dicoloring_merge dcol => x y /(congr1 val) /= /val_inj.
Qed.

(** A loopless digraph is dicoloured by giving each vertex its own colour. *)
Lemma dicolorable_card : irreflexive (@edge_rel D) -> dicolorable D #|D|.
Proof.
move=> loopless; apply/dicolorableP; exists enum_rank, (fun=> 0) => u v uv /enum_rank_inj eq_uv.
by rewrite eq_uv loopless in uv.
Qed.

Lemma dichromatic_number_le k : dicolorable D k -> dichromatic_number D <= k.
Proof.
move=> [col acyc]; rewrite /dichromatic_number.
have [lt_kD|le_Dk] := ltnP k #|D|.+1; last first.
  apply: leq_trans (ltnW le_Dk); elim/big_ind: _ => // [x y xD _|i _]; first by rewrite geq_min xD.
  by rewrite -ltnS.
have : Ordinal lt_kD \in index_enum 'I_#|D|.+1 by rewrite mem_index_enum.
elim: (index_enum _) => //= j r IH; rewrite inE big_cons => /predU1P[<-|kr].
  rewrite ifT ?geq_minl //; apply/existsP; exists [ffun x => col x].
  by apply/forallP => i; under eq_finset => v do rewrite ffunE.
by case: ifP => _; rewrite ?geq_min IH ?orbT.
Qed.

Lemma dichromatic_number_gt k :
  irreflexive (@edge_rel D) -> ~ dicolorable D k -> k < dichromatic_number D.
Proof.
move=> loopless ncol; have lt j : dicolorable D j -> k < j.
  by move=> dj; rewrite ltnNge; apply/negP => /(dicolorable_mono dj).
apply: (big_ind (fun m => k < m)) => [|x y|j /existsP[col /forallP acyc]].
  exact/lt/dicolorable_card.
  by rewrite leq_min => ->.
by apply: lt; exists col.
Qed.

End Dicoloring.

(** ** Depth-first search forests

A depth-first search of a digraph [D] gives a forest, described by the parent [par y] of each
vertex [y] ([None] for a root), and the finishing order [f] of the search.  Tree arcs go from a
parent to its child and decrease [f], and every other arc [u -- v] ([u != v]) either decreases
[f] or goes from [u] to an ancestor of [u] ([dfs_forest]).

The proof is by induction on the set [A] of vertices to be explored, all reachable inside [A]
from a set [X] of allowed roots: the search starts at [r] in [X], explores the set [R] of the
vertices that [r] reaches inside [A] (recursively, from the out-neighbours of [r]), then the rest
[A :\: R]; no arc leaves [R] inside [A]. *)

(** Induction along increasing values of [f]. *)
Lemma upward_ind (T : finType) (f : T -> nat) (P : T -> Prop) :
  (forall y, (forall x, f y < f x -> P x) -> P y) -> forall y, P y.
Proof.
move=> IH; elim/(size_ind (fun y => \max_z f z - f y)) => y IHy; apply: IH => x lt.
by apply: IHy; rewrite ltn_sub2l // (leq_trans lt) ?leq_bigmax.
Qed.

(** If [P] is closed along [e], a path whose last vertex is not in [P] avoids [P]. *)
Local Lemma path_notin (T : eqType) (e : rel T) (P : pred T) x p :
  (forall u w, e u w -> P u -> P w) -> path e x p -> ~~ P (last x p) -> all (predC P) (x :: p).
Proof.
move=> cl; elim: p x => [|y p IH] x /=; first by rewrite andbT.
case/andP=> exy /IH /[apply] /= /andP[nPy ->]; rewrite nPy !andbT.
by apply: contraNN nPy; apply: cl.
Qed.

Section DFS.
Variable D : diGraph.
Implicit Types (A X : {set D}) (par : D -> option D).

(** [x] is the parent of [y]. *)
Definition parent_rel par : rel D := fun x y => par y == Some x.

(** A search of the vertices of [A] from roots in [X]: tree arcs inside [A], roots in [X], and
    the arcs inside [A] decrease [f] or go to an ancestor. *)
Local Lemma dfs_on A X :
  (forall v, v \in A -> exists2 x, x \in X :&: A & connect (restrict A (--)) x v) ->
  exists par (f : D -> nat),
  [/\ forall x y, par y = Some x -> [/\ x \in A, y \in A, x -- y & f y < f x],
      forall y, y \in A -> par y = None -> y \in X &
      forall u v, u \in A -> v \in A -> u -- v -> u != v ->
        f v < f u \/ connect (parent_rel par) v u].
Proof.
have [n] := ubnP #|A|; elim: n A X => // n IH A X ltA reach.
have [A0|[v vA]] := set_0Vmem A.
  by exists (fun _ => None), (fun _ => 0); split=> // [y|u v]; rewrite A0 inE.
have [r /setIP[rX rA] _] := reach v vA.
pose e := restrict A (--); pose R := [set y in A | connect e r y].
have Rcl u w : e u w -> u \in R -> w \in R.
  move=> euw; rewrite !inE => /andP[_ ru]; rewrite (connect_trans ru) ?connect1 //.
  by move: euw; rewrite /e /= andbT => /andP[/andP[]].
pose A1 := R :\ r; pose A2 := A :\: R.
have A1E z : (z \in A1) = [&& z != r, z \in A & connect e r z] by rewrite !inE.
have A2E z : (z \in A2) = (z \notin R) && (z \in A) by rewrite !inE.
have rR : r \in R by rewrite inE rA connect0.
have ltr A' : A' \subset A :\ r -> #|A'| < n.
  by move=> sub; rewrite -ltnS (leq_trans _ ltA) // (cardsD1 r A) rA !ltnS subset_leq_card.
have [||par1 [f1 [F11 F12 F13]]] := IH A1 [set y | r -- y].
- by apply/ltr/subsetP => z; rewrite A1E !inE => /and3P[-> ->].
- move=> y; rewrite A1E => /and3P[yr yA ry].
  have ry' : r != y by rewrite eq_sym.
  case/(@connect_restrictP _ _ _ _ _ ry'): ry => -[|x p] /= [pth lst uq sub].
    by move/eqP: ry'; rewrite lst.
  case/andP: pth => rx pth; case/andP: uq => rnp uq.
  have epth : path e r (x :: p).
    by apply: path_rpath; rewrite /= ?rx ?pth // => z zp; apply: sub; rewrite inE zp orbT.
  have sub1 : {subset x :: p <= A1}.
    move=> z zp; have zr : z \in r :: x :: p by rewrite inE zp orbT.
    rewrite A1E (path_connect epth zr) sub // !andbT.
    by apply: contraNneq rnp => <-.
  exists x; first by rewrite in_setI sub1 ?mem_head // inE rx.
  apply/connectP; exists p; rewrite // path_rpath ?sub1 ?mem_head //.
  by move=> z zp; apply: sub1; rewrite inE zp orbT.
have [||par2 [f2 [F21 F22 F23]]] := IH A2 X.
- apply/ltr/subsetP => z; rewrite A2E in_setD1 => /andP[zR ->]; rewrite andbT.
  by apply: contraNneq zR => ->.
- move=> y; rewrite A2E => /andP[yR yA].
  have [x /setIP[xX xA] /connectP[p pth lst]] := reach y yA.
  move: yR; rewrite lst => /(path_notin Rcl pth) /= /andP[xR allR].
  have pA : {subset p <= A} by apply: rpath_sub pth.
  have inA2 z : z \in x :: p -> z \in A2.
    rewrite inE A2E => /predU1P[->|zp]; first by rewrite xR.
    by rewrite pA // andbT; apply: (allP allR).
  exists x; first by rewrite in_setI xX inA2 ?mem_head.
  apply/connectP; exists p => //; apply: (sub_in_path (P := mem A2)) pth.
    by move=> u w uA2 wA2 /= /andP[_ ->]; rewrite uA2 wA2.
  by apply/allP => z /inA2.
pose N := (\max_z f1 z).+1.
pose par y := if y \in A1 then Some (odflt r (par1 y)) else par2 y.
pose f y := if y \in A1 then f1 y else if y == r then N else f2 y + N.+1.
have rA1 : r \notin A1 by rewrite A1E eqxx.
have A2r z : z \in A2 -> (z \notin A1) && (z != r).
  rewrite A2E A1E => /andP[zR _]; apply/andP; split; last by apply: contraNneq zR => ->.
  by apply: contra zR => /and3P[_ zA rz]; rewrite inE zA rz.
have f1N z : f1 z < N by rewrite ltnS leq_bigmax.
have sub1 : subrel (parent_rel par1) (parent_rel par).
  move=> x y /eqP E; have [_ yA1 _ _] := F11 _ _ E.
  by rewrite /parent_rel /par yA1 E.
have sub2 : subrel (parent_rel par2) (parent_rel par).
  move=> x y /eqP E; have [_ /A2r/andP[yA1 _] _ _] := F21 _ _ E.
  by rewrite /parent_rel /par (negbTE yA1) E.
have root y : y \in A1 -> connect (parent_rel par) r y.
  elim/(@upward_ind _ f1): y => y IHy yA1; case E: (par1 y) => [x|].
    have [xA1 _ _ lt] := F11 _ _ E; apply: connect_trans (IHy x lt xA1) (connect1 _).
    exact: sub1 (introT eqP E).
  by apply: connect1; rewrite /parent_rel /par yA1 E.
have A1A z : z \in A1 -> z \in A by rewrite A1E => /and3P[].
have A2A z : z \in A2 -> z \in A by rewrite A2E => /andP[].
exists par, f; split.
- move=> x y; rewrite /par /f; case: ifP => yA1.
    case E: (par1 y) => [x'|] /= [<-].
      have [x'A1 _ x'y lt] := F11 _ _ E.
      by rewrite x'A1; split=> //; apply: A1A.
    by have := F12 _ yA1 E; rewrite inE (negbTE rA1) eqxx; split=> //; apply: A1A.
  move=> /F21[xA2 yA2 xy lt]; have /andP[xA1 xr] := A2r x xA2.
  have /andP[_ yr] := A2r y yA2.
  by rewrite (negbTE xA1) (negbTE xr) (negbTE yr) ltn_add2r; split=> //; apply: A2A.
- move=> y yA; rewrite /par; case: ifP => // yA1 E.
  have [->|yr] := eqVneq y r; first exact: rX.
  apply: F22 E; rewrite A2E yA andbT; apply: contraFN yA1 => yR.
  by rewrite A1E yr; rewrite inE in yR.
- move=> u w uA wA uw uDw; rewrite /f.
  have [uR|uR] := boolP (u \in R).
    have wR : w \in R by apply: Rcl uR; rewrite /e /= uA wA uw.
    have [eur|ur] := eqVneq u r.
      have wA1 : w \in A1 by rewrite in_setD1 wR andbT -eur eq_sym.
      by left; rewrite wA1 eur (negbTE rA1).
    have uA1 : u \in A1 by rewrite in_setD1 ur uR.
    have [->|wr] := eqVneq w r; first by right; apply: root.
    have wA1 : w \in A1 by rewrite in_setD1 wr wR.
    rewrite uA1 wA1; have [|con] := F13 u w uA1 wA1 uw uDw; first by left.
    by right; apply: connect_mono con.
  have uA2 : u \in A2 by rewrite A2E uR uA.
  have /andP[uA1 ur] := A2r u uA2; rewrite (negbTE uA1) (negbTE ur).
  have [wR|wR] := boolP (w \in R).
    left; apply: leq_trans (leq_addl (f2 u) N.+1); rewrite ltnS.
    case: ifP => wA1; first exact: ltnW.
    by case: eqP => // /eqP wr; move: wA1; rewrite in_setD1 wr wR.
  have wA2 : w \in A2 by rewrite A2E wR wA.
  have /andP[wA1 wr] := A2r w wA2; rewrite (negbTE wA1) (negbTE wr) ltn_add2r.
  have [|con] := F23 u w uA2 wA2 uw uDw; first by left.
  by right; apply: connect_mono con.
Qed.

Theorem dfs_forest : exists par (f : D -> nat),
  (forall x y, par y = Some x -> x -- y /\ f y < f x) /\
  (forall u v, u -- v -> u != v -> f v < f u \/ connect (parent_rel par) v u).
Proof.
have [|par [f [F1 _ F3]]] := @dfs_on setT setT.
  by move=> v _; exists v; rewrite ?inE ?connect0.
by exists par, f; split=> [x y /F1[]|u v]; last apply: F3; rewrite ?inE.
Qed.

End DFS.

(** ** Walks of the underlying graph *)

(** A vertex reachable from [u] in [D] is connected to [u] in the underlying graph. *)
Lemma connect_underlying (D : diGraph) (u v : D) :
  connect (@edge_rel D) u v -> connect (@edge_rel (underlying D)) u v.
Proof.
apply: connect_sub => {}u {}v uv; have [<-|nuv] := eqVneq u v; first exact: connect0.
by apply: connect1; rewrite /edge_rel /= nuv /= uv.
Qed.

(** ** Parity of permutations *)

(** A permutation of odd order is even. *)
Lemma odd_perm_odd_order (T : finType) (s : {perm T}) m :
  odd m -> (s ^+ m = 1)%g -> odd_perm s = false.
Proof.
have E i : odd_perm (s ^+ i)%g = odd i && odd_perm s.
  elim: i => [|i IH]; rewrite ?odd_perm1 // expgS odd_permM IH /=.
  by case: (odd_perm s); case: (odd i).
by move=> om sm; move: (E m); rewrite sm odd_perm1 om.
Qed.
