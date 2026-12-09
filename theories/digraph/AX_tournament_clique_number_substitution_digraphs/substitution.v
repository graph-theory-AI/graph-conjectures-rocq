(** * One substitution step

Let [D'] be obtained by substituting [G] for the vertex [u] of [D].

- Each vertex [y] of [G] gives an arc-preserving map from [D] to [D'], which sends [u] to [y].
- Orders of [D] and [G] combine lexicographically into an order of [D'] (the copy of [G] takes
  the place of [u]).  If no backward arc of [D] meets [u], then the backward arcs of [D'] are
  those of [D - u] and those of [G]: if neither has three vertices pairwise joined by backward
  arcs, neither has [D']. *)

From GraphTheory Require Import digraph.
From mathcomp Require Import boot.
From GC.GraphLib Require Import digraph.
From GC.digraph.AX_tournament_clique_number_substitution_digraphs Require main.
From GC.digraph.AX_tournament_clique_number_substitution_digraphs Require Import dicoloring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation digraph_subst := main.digraph_subst.

Section Substitution.
Variables (D : diGraph) (u : D) (G : diGraph).
Local Abbreviation D' := (digraph_subst u G).

(** The map from [D] to [D'] that sends [u] to [y]. *)
Definition subst_lift (y : G) (w : D) : D' := if insub w is Some x then inl x else inr y.

Lemma subst_liftE y w (wu : w != u) : subst_lift y w = inl (Sub w wu).
Proof. by rewrite /subst_lift insubT. Qed.

Lemma subst_lift_u y : subst_lift y u = inr y.
Proof. by rewrite /subst_lift insubF ?eqxx. Qed.

Lemma subst_lift_inj y : injective (subst_lift y).
Proof.
move=> w1 w2; rewrite /subst_lift.
by case: insubP => [x1 _ <-|/negPn/eqP->]; case: insubP => [x2 _ <-|/negPn/eqP->] // [->].
Qed.

Lemma subst_lift_hom y : irreflexive (@edge_rel D) ->
  forall w1 w2, w1 -- w2 -> subst_lift y w1 -- subst_lift y w2.
Proof.
move=> loopless w1 w2; rewrite /subst_lift.
case: insubP => [x1 _ <-|/negPn/eqP->]; case: insubP => [x2 _ <-|/negPn/eqP->] //=.
by rewrite loopless.
Qed.

(** The lexicographic order of [D']. *)
Variables (f : D -> nat) (g : G -> nat).

Definition subst_base := (\max_y g y).+2.

Definition subst_num (w : D') : nat :=
  match w with
  | inl x => f (val x) * subst_base + 0
  | inr y => f u * subst_base + (g y).+1
  end.

Lemma subst_num_small y : (g y).+1 < subst_base.
Proof. by rewrite ltnS ltnS; apply: leq_bigmax. Qed.

Hypothesis f_inj : injective f.

Lemma subst_num_inj : injective g -> injective subst_num.
Proof.
have lt0 : 0 < subst_base by [].
move=> g_inj [x|y] [x'|y'] /lex_inj.
- by move=> /(_ lt0 lt0) [/f_inj/val_inj ->].
- by move=> /(_ lt0 (subst_num_small _)) [_ /eqP].
- by move=> /(_ (subst_num_small _) lt0) [_ /eqP].
by move=> /(_ (subst_num_small _) (subst_num_small _)) [_ [/g_inj ->]].
Qed.

Lemma subst_num_ltE :
  [/\ forall x x', (subst_num (inl x) < subst_num (inl x')) = (f (val x) < f (val x')),
      forall y y', (subst_num (inr y) < subst_num (inr y')) = (g y < g y'),
      forall x y, (subst_num (inl x) < subst_num (inr y)) = (f (val x) < f u)
    & forall x y, (subst_num (inr y) < subst_num (inl x)) = (f u < f (val x))].
Proof.
split=> [x x'|y y'|[x xu] y|x y].
all: rewrite /= lex_ltE ?subst_num_small ?ltnn ?ltnS ?andbF ?orbF //.
  by rewrite eqxx.
by rewrite (inj_eq f_inj) (negbTE xu) orbF.
Qed.

(** The backward pairs of [D'], in terms of those of [D] and [G]. *)
Lemma subst_backE :
  [/\ forall x x', back subst_num (inl x) (inl x') = back f (val x) (val x'),
      forall y y', back subst_num (inr y) (inr y') = back g y y'
    & forall x y, back subst_num (inl x) (inr y) = back f (val x) u].
Proof. by have [ll rr lr rl] := subst_num_ltE; split=> *; rewrite /back ?ll ?rr ?lr ?rl. Qed.

Hypothesis u_free : forall w, ~~ back f u w.

Lemma subst_back_free :
  back_triangle_free f -> back_triangle_free g -> back_triangle_free subst_num.
Proof.
have [ll rr lr] := subst_backE.
have lr' x y : back subst_num (inl x) (inr y) = false by rewrite lr back_sym; apply/negbTE.
have rl y x : back subst_num (inr y) (inl x) = false by rewrite back_sym lr'.
move=> free_f free_g [a|a] [b|b] [c|c]; rewrite ?ll ?rr ?rl ?lr' //.
- exact: free_f.
- exact: free_g.
Qed.

(** A vertex [w] other than [u] that is joined to no vertex by a backward arc keeps this
    property in [D']. *)
Lemma subst_lift_free y w : w != u -> (forall z, ~~ back f w z) ->
  forall z, ~~ back subst_num (subst_lift y w) z.
Proof.
have [ll _ lr] := subst_backE.
by move=> wu w_free [x|y']; rewrite subst_liftE ?ll ?lr.
Qed.

End Substitution.
