(** * A counterexample for k = 4

Let G be the blow-up of the directed triangle 0 -> 1 -> 2 -> 0 in which each vertex is replaced
by two copies (6 vertices, the arcs from the part of i to the part of i + 1).  It is oriented and
every vertex has in-degree and out-degree 2 = ⌈4/2⌉.  Let P be the orientation
x0 -> x1 <- x2 <- x3 -> x4 of the path with 4 edges; it is not antidirected, since x2 has an
in-neighbour and an out-neighbour.  P is not a subdigraph of G: the in-neighbours of a vertex of
G lie in one part, and so do its out-neighbours, so that the images of x0 and x2 (in-neighbours
of the image of x1) and of x2 and x4 (out-neighbours of the image of x3) would be three distinct
vertices of a part of size 2.

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks/2503.23191__00/output.md
(gpt-5.6-sol), smallest instance k = 4 of its family.  The finite facts are decided by
computation. *)

From GraphTheory Require Import preliminaries sgraph digraph.
From GC.GraphLib Require digraph.
From GC.GraphLib Require Import misc(all1P, all2P, all3P, card_count).
From GC.digraph.AX_oriented_graph_semidegree_non_antidirected_paths Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation oriented := main.oriented.
Abbreviation oriented_path := main.oriented_path.
Abbreviation outdeg := main.outdeg.
Abbreviation indeg := main.indeg.
Abbreviation min_semidegree_ge := main.min_semidegree_ge.
Abbreviation antidirected := main.antidirected.
Abbreviation subdigraph := main.subdigraph.

(** ** The digraphs *)

(** The directed triangle 0 -> 1 -> 2 -> 0. *)
Abbreviation C3 := (GC.GraphLib.digraph.dicycle_digraph 3).

(** Its blow-up with parts of size 2: the vertex (i, a) is the copy a of i. *)
Definition G : diGraph := GC.GraphLib.digraph.digraph_blowup C3 2.

(** The orientation 0 -> 1 <- 2 <- 3 -> 4 of the path with 4 edges. *)
Definition P : diGraph :=
  DiGraph (fun i j : 'I_5 => (val i, val j) \in [:: (0, 1); (2, 1); (3, 2); (3, 4)]).

(** The vertex x_i of P ([inZp] rather than [inord], which does not compute). *)
Definition x (i : nat) : P := @inZp 4 i.

(** ** Decision by computation

Finite universal statements are decided as [all] on [enum] ([all1P], [all2P], [all3P]).  The
enumeration of an ordinal type does not compute ([insub] relies on the opaque [idP]), so it is
first rewritten with [enum_ordSl]; [card] is locked, so cardinals are first rewritten as counts
([card_count]). *)

Lemma enumG : enum G = [seq (i, a) | i <- enum 'I_3, a <- enum 'I_2].
Proof. by rewrite enumT unlock. Qed.

(** ** Properties of G *)

Lemma G_oriented : oriented G.
Proof.
move=> u v; apply/implyP; move: u v; apply: all2P.
by rewrite enumG !enum_ordSl enum_ord0; vm_compute.
Qed.

Lemma G_semidegree : min_semidegree_ge G 2.
Proof.
move=> v; rewrite /outdeg /indeg !cardsE !card_count; apply/andP; move: v; apply: all1P.
by rewrite enumG !enum_ordSl enum_ord0; vm_compute.
Qed.

(** Two in-neighbours of a vertex lie in one part, and so do two out-neighbours. *)
Lemma in_part (u v w : G) : u -- w -> v -- w -> u.1 = v.1.
Proof. by move=> /eqP uw /eqP vw; apply: (can_inj (@ordSK 3)); rewrite uw vw. Qed.

Lemma out_part (u v w : G) : w -- u -> w -- v -> u.1 = v.1.
Proof. by move=> /eqP <- /eqP. Qed.

(** A part has no three distinct vertices. *)
Lemma part_small (u v w : G) : u.1 = v.1 -> v.1 = w.1 -> [|| u == v, v == w | u == w].
Proof.
have h : forall u v w : G, (u.1 == v.1) ==> (v.1 == w.1) ==> [|| u == v, v == w | u == w].
  by apply: all3P; rewrite enumG !enum_ordSl enum_ord0; vm_compute.
by move=> uv vw; move: (h u v w); rewrite uv vw !eqxx.
Qed.

(** ** Properties of P *)

Lemma P_path : oriented_path P 4.
Proof.
split=> [u v|]; first by apply/implyP; move: u v; apply: all2P; rewrite !enum_ordSl enum_ord0.
constructor; apply: eq_diso => u v; apply/eqP; move: u v; apply: all2P.
by rewrite !enum_ordSl enum_ord0; vm_compute.
Qed.

Lemma P_not_antidirected : ~ antidirected P.
Proof.
move/(_ (x 2)); rewrite /indeg /outdeg !cardsE !card_count !enum_ordSl enum_ord0.
by vm_compute => -[].
Qed.

Lemma no_embedding : ~ subdigraph P G.
Proof.
move=> [f [inj arc]].
have e02 : (f (x 0)).1 = (f (x 2)).1 by apply: (in_part (w := f (x 1))); apply: arc.
have e24 : (f (x 2)).1 = (f (x 4)).1 by apply: (out_part (w := f (x 3))); apply: arc.
by case/or3P: (part_small e02 e24) => /eqP/inj.
Qed.

(** ** The counterexample *)

Lemma counterexample : ~ main.AX_oriented_graph_semidegree_non_antidirected_paths.
Proof.
move=> /(_ 4 G _ G_oriented G_semidegree P P_path P_not_antidirected) h.
by apply/no_embedding/h; rewrite card_prod !card_ord.
Qed.
