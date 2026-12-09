(** * The gadget of a graph

Let [H] be a graph whose vertices are ranked by [enum_rank].  The digraph [gadget H] has a vertex
[inl x] for each vertex [x] of [H], with an arc from [inl x] to [inl y] when [xy] is an edge and
[y] has a lower rank, and a slot [inr (a, b)] for each pair of vertices.  When [ab] is an edge and
[a] has a lower rank than [b], there are arcs from [inl a] to [inr (a, b)] and from [inr (a, b)]
to [inl b], forming a directed triangle with the arc from [inl b] to [inl a].  The other slots
are isolated vertices (this avoids a subtype of edges).

- The gadget is oriented and is dicoloured with two colours: the vertices [inl x] (arcs decrease
  the rank) and the slots (no arc).
- Order the vertices [inl x] by rank, and put each slot [inr (a, b)] just after [inl a].  The
  backward arcs are then the arcs between vertices [inl x], that is, the edges of [H].  Hence no
  backward arc meets a slot, and no three vertices are pairwise joined by backward arcs if [H] is
  triangle-free. *)

From GraphTheory Require Import sgraph digraph.
From mathcomp Require Import boot.
From GC.GraphLib Require Import misc digraph.
From GC.digraph.AX_tournament_clique_number_substitution_digraphs Require Import dicoloring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Gadget.
Variable H : sgraph.

Local Abbreviation rk x := (nat_of_ord (@enum_rank H x)).

Lemma rk_inj : injective (fun x => rk x).
Proof. by move=> x y /val_inj/enum_rank_inj. Qed.

(** [ab] is an edge of [H] and [a] has a lower rank than [b]. *)
Definition gadget_edge (a b : H) : bool := (a -- b) && (rk a < rk b).

Lemma gadget_edgeP a b : a -- b -> gadget_edge a b \/ gadget_edge b a.
Proof.
move=> ab; rewrite /gadget_edge ab sg_sym ab /=.
case: (ltngtP (rk a) (rk b)) => [|| /rk_inj eq_ab]; [by left | by right |].
by rewrite eq_ab sg_irrefl in ab.
Qed.

Definition gadget_rel (v w : H + H * H) : bool :=
  match v, w with
  | inl x, inl y => (x -- y) && (rk y < rk x)
  | inl x, inr e => (x == e.1) && gadget_edge e.1 e.2
  | inr e, inl y => (y == e.2) && gadget_edge e.1 e.2
  | inr _, inr _ => false
  end.

Definition gadget : diGraph := DiGraph gadget_rel.

Lemma gadget_arcE (v w : gadget) : v -- w = gadget_rel v w.
Proof. by []. Qed.

Lemma gadget_triangle a b : gadget_edge a b ->
  [/\ (inl a : gadget) -- inr (a, b), (inr (a, b) : gadget) -- inl b
    & (inl b : gadget) -- inl a].
Proof.
by move=> ab; rewrite !gadget_arcE /= !eqxx ab; case/andP: ab => ab ->; rewrite sg_sym ab.
Qed.

Lemma gadget_oriented : oriented gadget.
Proof.
move=> [x|[a b]] [y|[c d]]; rewrite !gadget_arcE //=.
- by case/andP=> _ lt; rewrite negb_and -leqNgt ltnW ?orbT.
- case/andP=> /eqP-> /andP[cd _]; apply/negP => /andP[/eqP eq_cd _].
  by rewrite eq_cd sg_irrefl in cd.
- case/andP=> /eqP-> /andP[ab _]; apply/negP => /andP[/eqP eq_ba _].
  by rewrite eq_ba sg_irrefl in ab.
Qed.

Lemma gadget_dicolorable : dicolorable gadget 2.
Proof.
apply/dicolorableP; exists (fun v : gadget => if v is inl _ then ord0 else ord_max).
exists (fun v : gadget => if v is inl x then #|H| - rk x else 0).
by move=> [x|e] [y|e']; rewrite gadget_arcE //= => /andP[_ lt] _; rewrite ltn_sub2l.
Qed.

(** The order of the gadget. *)
Definition gadget_num (v : gadget) : nat :=
  match v with
  | inl x => rk x * #|H|.+1 + 0
  | inr e => rk e.1 * #|H|.+1 + (rk e.2).+1
  end.

Lemma gadget_num_inj : injective gadget_num.
Proof.
have lt x : (rk x).+1 < #|H|.+1 := ltn_ord (enum_rank x).
move=> [x|[a b]] [y|[c d]] /lex_inj.
- by move=> /(_ isT isT) [/rk_inj ->].
- by move=> /(_ isT (lt _)) [_ /eqP].
- by move=> /(_ (lt _) isT) [_ /eqP].
- by move=> /(_ (lt _) (lt _)) /= [/rk_inj -> [/rk_inj ->]].
Qed.

Lemma gadget_back_slot e w : back gadget_num (inr e) w = false.
Proof.
have lt x : (rk x).+1 < #|H|.+1 := ltn_ord (enum_rank x).
case: e w => a b [y|e]; rewrite /back !gadget_arcE /= !lex_ltE ?andbF //.
apply/negP => /orP[] /and3P[lt_ /eqP eq_y /andP[_ ab]]; subst y; first by rewrite ltnn in lt_.
by move: lt_; rewrite ltnNge (ltnW ab) eq_sym (ltn_eqF ab).
Qed.

Lemma gadget_backE x y : back gadget_num (inl x) (inl y) = x -- y.
Proof.
rewrite /back !gadget_arcE /= !lex_ltE // ltnn !andbF !orbF [y -- x]sg_sym.
by case: (ltngtP (rk x) (rk y)) => [||/rk_inj->] /=; rewrite ?andbT ?orbF ?sg_irrefl.
Qed.

Lemma gadget_back_free : triangle_free H -> back_triangle_free gadget_num.
Proof.
have slot' e w : back gadget_num w (inr e) = false by rewrite back_sym gadget_back_slot.
move=> tf [x|e] [y|e'] [z|e'']; rewrite ?gadget_back_slot ?slot' ?gadget_backE // => xy yz xz.
by apply: (tf x y z) => //; rewrite sg_sym.
Qed.

End Gadget.
