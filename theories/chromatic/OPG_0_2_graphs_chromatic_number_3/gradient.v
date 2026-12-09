(** * Square-closed edge functions of (0,2)-graphs are gradients

Let [G] be a (0,2)-graph and [f] a rational function on the ordered pairs of adjacent vertices
which is antisymmetric ([f y x = - f x y]) and square-closed: [f a b + f b c = f a d + f d c]
for all paths [a b c] and [a d c].  Then [f] is a gradient: there is [h] with
[f x y = h y - h x] on every edge.

Proof.  Linear algebra splits [f] as [dh + e] with [e] divergence-free (orthogonal to the
gradients).  The function [e] is antisymmetric and square-closed too, and a maximum principle
shows that it vanishes: if [e u v] is maximal, each neighbour [b <> u] of [v] lies with [u], [v]
on a unique 4-cycle [u v b a], which bounds [e v b] by [e u a]; summing over [b] gives
[e u v <= - e u v] by the divergence condition at [u] and [v]. *)

From GraphTheory Require Import digraph sgraph.
From GC.GraphLib Require Import linear_algebra(row_ker_decomp).
From mathcomp Require Import boot order algebra.
From GC.chromatic.OPG_0_2_graphs_chromatic_number_3 Require main.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.Theory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Abbreviation common_neigh := main.common_neigh.
Abbreviation zero_two_graph := main.zero_two_graph.

Section Gradient.

Variable G : sgraph.

(** The incidence matrix of [G], with rows indexed by the vertices [z] and columns by the
    ordered pairs [(x, y)]: the entry is [[z == y] - [z == x]] if [x -- y] and [0] otherwise. *)
Definition incidence : 'M[rat]_(#|G|, #|{: G * G}|) :=
  \matrix_(i, j) let: (x, y) := enum_val j in
    if x -- y then (enum_val i == y)%:R - (enum_val i == x)%:R else 0.

(** Every function on the pairs is a gradient plus a divergence-free function. *)
Lemma grad_div_decomp (f : G -> G -> rat) :
  exists h : G -> rat, exists2 e : G -> G -> rat,
    forall x y, x -- y -> f x y = h y - h x + e x y &
    forall z, \sum_(x in N(z)) (e x z - e z x) = 0.
Proof.
have sum_rank (T : finType) (F : 'I_#|T| -> rat) : \sum_i F i = \sum_t F (enum_rank t).
  by rewrite (reindex enum_rank); first by exists enum_val => i _; rewrite ?enum_valK ?enum_rankK.
have sum_pairs (F : G * G -> rat) : \sum_p F p = \sum_a \sum_b F (a, b).
  by rewrite pair_bigA; apply: eq_bigr => -[].
have [hv [ev wE divE]] := row_ker_decomp incidence (\row_j f (enum_val j).1 (enum_val j).2).
exists (fun z => hv 0 (enum_rank z)), (fun x y => ev 0 (enum_rank (x, y))).
  move=> x y xy; move/matrixP/(_ 0 (enum_rank (x, y))): wE; rewrite !mxE enum_rankK /= => ->.
  congr (_ + _); rewrite sum_rank.
  under eq_bigr do rewrite mxE !enum_rankK /= xy mulrBr !mulr_natr !mulrb.
  by rewrite sumrB -!big_mkcond /= !big_pred1_eq.
move=> z; move/matrixP/(_ 0 (enum_rank z)): divE; rewrite !mxE => divE; apply: etrans divE.
rewrite sum_rank sum_pairs.
under [RHS]eq_bigr do under eq_bigr do rewrite !mxE !enum_rankK /=.
have delta (F : G -> rat) y : \sum_x F x * (y == x)%:R = F y.
  by under eq_bigr do rewrite mulr_natr mulrb eq_sym; rewrite -big_mkcond big_pred1_eq.
have splitM (a b c : rat) (P : bool) :
  a * (if P then b - c else 0) = (if P then a else 0) * b - (if P then a else 0) * c.
  by case: P; rewrite ?mul0r ?mulr0 ?subrr // mulrBr.
under [RHS]eq_bigr do under eq_bigr do rewrite splitM.
under [RHS]eq_bigr do rewrite sumrB delta -mulr_suml.
rewrite !sumrB delta -!big_mkcond /=.
by congr (_ - _); apply: eq_bigl => x; rewrite in_opn // sg_sym.
Qed.

Hypothesis zt : zero_two_graph G.

(** If [x -- y] and [x -- c] with [c != y], then [y] has exactly one neighbour [b != x] adjacent
    to [c]: the common neighbours of [y] and [c] are [x] and [b]. *)
Lemma unique_fourth (x y c : G) :
  x -- y -> x -- c -> c != y -> \sum_(b in N(y) :\ x) (c -- b)%:R = 1 :> rat.
Proof.
move=> xy xc cy.
have xC : x \in common_neigh y c by rewrite !inE (sg_sym y) (sg_sym c) xy xc.
have /= := cardsD1 x (common_neigh y c).
rewrite eq_sym in cy; case: (zt cy) => [/eqP|->].
  by rewrite cards_eq0 => /eqP c0; rewrite c0 inE in xC.
rewrite xC add1n => -[c1]; rewrite -[RHS](mulr1n 1) c1 -sumr_const big_mkcond [RHS]big_mkcond.
by apply: eq_bigr => b _; rewrite !inE; case: (b != x); case: (y -- b); case: (c -- b).
Qed.

(** Maximum principle: an antisymmetric, divergence-free function on the pairs of adjacent
    vertices which takes the same sum along the two sides of every 4-cycle vanishes. *)
Lemma div_free_zero (e : G -> G -> rat) :
  (forall x y, x -- y -> e y x = - e x y) ->
  (forall a b c d, a -- b -> b -- c -> a -- d -> d -- c -> e a b + e b c = e a d + e d c) ->
  (forall z, \sum_(x in N(z)) e z x = 0) ->
  forall x y, x -- y -> e x y = 0.
Proof.
move=> anti sq div.
suff le0 x y : x -- y -> e x y <= 0.
  by move=> x y xy; apply/eqP; rewrite eq_le le0 //= -oppr_le0 -anti ?le0 // sg_sym.
move=> xy.
have [[u v] /= uv maxe] := @arg_maxP _ _ _ (x, y) (fun p => p.1 -- p.2) (fun p => e p.1 p.2) xy.
apply: le_trans (maxe (x, y) xy) _; set M := e u v.
have sB : \sum_(b in N(v) :\ u) e v b = M.
  move: (div v) => /eqP; rewrite (big_setD1 u) ?in_opn 1?sg_sym // anti //.
  by rewrite /= addrC subr_eq0 => /eqP.
have sA : \sum_(a in N(u) :\ v) e u a = - M.
  by move: (div u) => /eqP; rewrite (big_setD1 v) ?in_opn //= addrC addr_eq0 => /eqP.
have : M <= - M.
  rewrite -[X in X <= _]sB -sA.
  have -> : \sum_(b in N(v) :\ u) e v b =
            \sum_(b in N(v) :\ u) \sum_(a in N(u) :\ v) (b -- a)%:R * e v b.
    apply: eq_bigr => b; rewrite !inE => /andP[bu vb].
    by rewrite -mulr_suml unique_fourth ?mul1r // sg_sym.
  rewrite exchange_big /=; apply: ler_sum => a; rewrite !inE => /andP[av ua].
  have -> : e u a = \sum_(b in N(v) :\ u) (a -- b)%:R * e u a.
    by rewrite -mulr_suml unique_fourth ?mul1r.
  apply: ler_sum => b; rewrite !inE => /andP[bu vb]; rewrite sg_sym.
  case: (boolP (a -- b)) => ab; rewrite ?mul0r // !mul1r.
  by rewrite -(lerD2l M) /M (sq _ _ _ a) // [e u v + _]addrC lerD2l (maxe (a, b)).
by rewrite -subr_ge0 -opprD oppr_ge0 -mulr2n pmulrn_lle0.
Qed.

(** The gradient lemma. *)
Lemma square_closed_gradient (f : G -> G -> rat) :
  (forall x y, x -- y -> f y x = - f x y) ->
  (forall a b c d, a -- b -> b -- c -> a -- d -> d -- c -> f a b + f b c = f a d + f d c) ->
  exists h : G -> rat, forall x y, x -- y -> f x y = h y - h x.
Proof.
move=> fanti fsq; have [h [e fE div]] := grad_div_decomp f; exists h.
have eE x y : x -- y -> e x y = f x y - (h y - h x).
  by move=> /fE ->; rewrite addrC addKr.
have anti x y : x -- y -> e y x = - e x y.
  move=> xy; rewrite (eE x y xy) (eE y x); first by rewrite sg_sym.
  by rewrite (fanti _ _ xy) !opprB addrC.
suff e0 : forall x y, x -- y -> e x y = 0 by move=> x y xy; rewrite fE // e0 // addr0.
apply: (div_free_zero anti).
  move=> a b c d ab bc ad dc; rewrite (eE _ _ ab) (eE _ _ bc) (eE _ _ ad) (eE _ _ dc).
  rewrite [LHS]addrACA [RHS]addrACA (fsq _ _ _ _ ab bc ad dc) -!opprD.
  by rewrite (addrC (h b - _)) (addrC (h d - _)) !addrA !subrK.
move=> z; have : \sum_(x in N(z)) - (e z x *+ 2) = 0.
  rewrite -[RHS](div z); apply: eq_bigr => x; rewrite in_opn => zx.
  by rewrite (anti _ _ zx) mulr2n opprD.
by move/eqP; rewrite sumrN sumrMnl oppr_eq0 mulrn_eq0 => /eqP.
Qed.

End Gradient.
