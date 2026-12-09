(** * The vertices of the 3-subdivision as branches and arcs

The 3-subdivision of [G] replaces each edge [uv] by a path [u, (u->v), (v->u), v].  Its vertices
are the branches [inl v] (the vertices of [G]) and the arcs [inr (e, i)]: the arc [inr (e, 0)]
is next to [(val e).1] and points to [(val e).2], the arc [inr (e, 1)] the other way.  An arc
has a tail [tl] (the branch it is adjacent to) and a head [hd], and [twin] exchanges the two arcs
of an edge.  Two vertices of [G^(3/3)] are adjacent only if they are in [conflict]:
- two branches if they are adjacent in [G];
- a branch and an arc if the branch is the tail or the head of the arc;
- two arcs if they have the same tail, or the head of one is the tail of the other
  [conflict_frac]. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From GC.homomorphism.OPG_fractional_power_chromatic_3_3_2_delta Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation subdivision := main.subdivision.
Abbreviation fractional_power := main.fractional_power.

Section Arcs.
Variable G : sgraph.
Implicit Types (u v t h : G) (x y z a b : subdivision G 3).

(** Arcs, their tail and their head (a branch is its own tail and head). *)
Definition isarc z : bool := if z is inr _ then true else false.

Definition tl z : G :=
  match z with inl v => v | inr (e, i) => if val i == 0 then (val e).1 else (val e).2 end.

Definition hd z : G :=
  match z with inl v => v | inr (e, i) => if val i == 0 then (val e).2 else (val e).1 end.

(** The other arc of the same edge. *)
Definition twin z : subdivision G 3 :=
  if z is inr (e, i) then inr (e, if val i == 0 then ord_max else ord0) else z.

(** ** Adjacency in the subdivision *)

Lemma adj_inl u z : (inl u : subdivision G 3) -- z = isarc z && (tl z == u).
Proof.
by case: z => [v|[e [[|[|]] i]]] //=; rewrite /edge_rel /= ?andbF ?orbF ?andbT // eq_sym.
Qed.

Lemma adj_arc a z : isarc a ->
  a -- z = if isarc z then z == twin a else z == inl (tl a).
Proof.
case: a => [//|[e [[|[|k]] Hi]]] _; case: z => [v|[e2 [[|[|l]] Hj]]] //=; rewrite /edge_rel /=.
all: rewrite ?(inj_eq inl_inj) ?(inj_eq inr_inj) ?xpair_eqE -?val_eqE /= ?andbT ?andbF ?orbF.
all: by rewrite ?eqxx ?andbT.
Qed.

(** ** Tails, heads and twins *)

Lemma tl_twin z : tl (twin z) = hd z.
Proof. by case: z => [v|[e [[|[|k]] Hi]]]. Qed.

Lemma hd_twin z : hd (twin z) = tl z.
Proof. by case: z => [v|[e [[|[|k]] Hi]]]. Qed.

Lemma isarc_twin z : isarc (twin z) = isarc z.
Proof. by case: z => [v|[e i]]. Qed.

Lemma twinK : involutive twin.
Proof. by case=> [v|[e [[|[|k]] Hi]]] //=; congr inr; congr pair; apply: val_inj. Qed.

Lemma branchE z : ~~ isarc z -> z = inl (tl z).
Proof. by case: z => [v|[e i]]. Qed.

Lemma arc_adj a : isarc a -> tl a -- hd a.
Proof.
case: a => [//|[[[x y] /= /andP[xy _]] [[|[|k]] Hi]]] _ //=; by rewrite // sg_sym.
Qed.

Lemma tl_neq_hd a : isarc a -> (tl a == hd a) = false.
Proof. by move=> /arc_adj; apply: contraTF => /eqP->; rewrite sg_irrefl. Qed.

(** An arc is determined by its tail and its head. *)
Lemma arc_inj a b : isarc a -> isarc b -> tl a = tl b -> hd a = hd b -> a = b.
Proof.
case: a b => [//|[e [[|[|k]] Hi]]] [//|[e' [[|[|l]] Hj]]] _ _ //=.
all: have /andP[_ r1] := valP e; have /andP[_ r2] := valP e'.
all: case: e e' r1 r2 => [[x y] ?] [[x' y'] ?] /= r1 r2 ex ey; subst.
all: try by congr inr; congr pair; apply: val_inj.
all: by have := ltn_trans r1 r2; rewrite ltnn.
Qed.

(** Every edge [t -- h] has an arc from [t] to [h]. *)
Lemma arc_ex t h : t -- h -> exists a, [/\ isarc a, tl a = t & hd a = h].
Proof.
move=> th; case: (ltngtP (enum_rank t) (enum_rank h)) => [lt|lt|/val_inj/enum_rank_inj e].
- have o : main.oriented_edge (t, h) by rewrite /main.oriented_edge th lt.
  by exists (inr (exist _ (t, h) o, ord0)).
- have o : main.oriented_edge (h, t) by rewrite /main.oriented_edge sg_sym th lt.
  by exists (inr (exist _ (h, t) o, ord_max)).
- by rewrite e sg_irrefl in th.
Qed.

(** ** Conflicts *)

(** The pairs of vertices at distance at most 3 in the subdivision (and some more pairs). *)
Definition conflict x y : bool :=
  match isarc x, isarc y with
  | false, false => tl x -- tl y
  | false, true => (tl x == tl y) || (tl x == hd y)
  | true, false => (tl y == tl x) || (tl y == hd x)
  | true, true => [|| tl x == tl y, hd x == tl y | hd y == tl x]
  end.

Lemma conflict_aa a b : isarc a -> isarc b ->
  conflict a b = [|| tl a == tl b, hd a == tl b | hd b == tl a].
Proof. by rewrite /conflict => -> ->. Qed.

Lemma conflict_ab a v : isarc a -> conflict a (inl v) = (v == tl a) || (v == hd a).
Proof. by rewrite /conflict => ->. Qed.

Lemma conflict_bb u v : conflict (inl u) (inl v) = u -- v.
Proof. by []. Qed.

Lemma conflict_sym : symmetric conflict.
Proof.
move=> x y; rewrite /conflict; case: (isarc x); case: (isarc y) => //; last exact: sg_sym.
by rewrite [tl x == _]eq_sym [_ || (_ == _)]orbC.
Qed.

Lemma dom_branch u y : (inl u : subdivision G 3) -*- y -> y = inl u \/ isarc y /\ tl y = u.
Proof. by case/orP=> [/eqP->|]; [left | rewrite adj_inl => /andP[? /eqP]; right]. Qed.

Lemma dom_arc a y : isarc a -> a -*- y -> [\/ y = a, y = twin a | y = inl (tl a)].
Proof.
by move=> aA /orP[/eqP->|]; [constructor | rewrite adj_arc //; case: ifP => _ /eqP->; constructor].
Qed.

(** The vertices at distance at most 2 from [x]. *)
Definition near2 x b : bool :=
  if isarc x then
    [|| b == x, b == twin x, ~~ isarc b && ((tl b == tl x) || (tl b == hd x)) |
        isarc b && (tl b == tl x)]
  else (b == x) || isarc b && ((tl b == tl x) || (hd b == tl x)).

Lemma near2P x a b : x -*- a -> a -*- b -> near2 x b.
Proof.
rewrite /near2; case: (boolP (isarc x)) => xA.
  move=> /(dom_arc xA)[->|->|->].
  - by move=> /(dom_arc xA)[->|->|->]; rewrite ?eqxx ?orbT.
  - have rA : isarc (twin x) by rewrite isarc_twin.
    by move=> /(dom_arc rA)[->|->|->]; rewrite ?twinK ?tl_twin ?eqxx ?orbT.
  - by move=> /dom_branch[->|[bA ->]]; rewrite /= ?bA eqxx !orbT.
rewrite [x]branchE //= => /dom_branch[->|[aA <-]].
  by move=> /dom_branch[->|[bA ->]]; rewrite ?eqxx ?bA ?orbT.
by move=> /(dom_arc aA)[->|->|->]; rewrite ?isarc_twin ?hd_twin ?aA ?eqxx ?orbT.
Qed.

Lemma near2_conflict x b y : near2 x b -> b -*- y -> x != y -> conflict x y.
Proof.
rewrite /near2 /conflict; case: (boolP (isarc x)) => xA.
  case/or4P => [/eqP->|/eqP->|/andP[bA /orP[]/eqP tb]|/andP[bA /eqP tb]].
  - by move=> /(dom_arc xA)[->|->|->]; rewrite /= ?isarc_twin ?xA ?tl_twin ?eqxx ?orbT.
  - have rA : isarc (twin x) by rewrite isarc_twin.
    by move=> /(dom_arc rA)[->|->|->]; rewrite /= ?twinK ?isarc_twin ?xA ?tl_twin ?eqxx ?orbT.
  - by rewrite [b]branchE // => /dom_branch[->|[yA ->]]; rewrite /= ?yA tb eqxx ?orbT.
  - by rewrite [b]branchE // => /dom_branch[->|[yA ->]]; rewrite /= ?yA tb eqxx ?orbT.
  - by move=> /(dom_arc bA)[->|->|->]; rewrite /= ?isarc_twin ?bA ?hd_twin ?tl_twin tb ?eqxx ?orbT.
case/orP=> [/eqP->|/andP[bA /orP[]/eqP tb]].
- by rewrite [x]branchE // => /dom_branch[->|[yA ->]]; rewrite ?eqxx //= yA.
- move=> /(dom_arc bA)[->|->|->]; rewrite /= ?isarc_twin ?bA ?hd_twin ?tl_twin tb ?eqxx ?orbT //.
  by rewrite -branchE ?eqxx.
- move=> /(dom_arc bA)[->|->|->]; rewrite /= ?isarc_twin ?bA ?hd_twin ?tl_twin ?tb ?eqxx ?orbT //.
  by rewrite -tb sg_sym arc_adj.
Qed.

(** Adjacent vertices of [G^(3/3)] are in conflict. *)
Lemma conflict_frac x y : (x : fractional_power G 3 3) -- y -> conflict x y.
Proof.
have ball3 x' y' : y' \in main.ball 3 x' -> x' != y' -> conflict x' y'.
  move=> /bigcupP[b /bigcupP[a /bigcupP[z /set1P -> xa] ab] bY].
  by rewrite !in_cln in xa ab bY; apply: near2_conflict bY; apply: near2P ab.
case/andP=> xy /orP[/ball3|/ball3]; first exact.
by rewrite eq_sym conflict_sym; apply.
Qed.

End Arcs.
