(** * Full vertices, a matching of the full vertices, and parents

A vertex is full if its degree is the maximum degree [Delta G].  Every set [X] of full vertices
has an injective map [p] to neighbours, by Hall's theorem: [X] sends [Delta G * #|Y|] edges to
[NS(Y)] for [Y] in [X], and each vertex of [NS(Y)] receives at most [Delta G] of them
[full_matching].  If [S] is a maximal stable set containing [X], every vertex [x] outside [S] has
a parent [f x], a neighbour in [S], and [f] inverts [p] on [X] [parent_ex]. *)

From GraphTheory Require Import preliminaries digraph sgraph connectivity dom.
From GC.homomorphism.OPG_fractional_power_chromatic_3_3_2_delta Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation Delta := main.Delta.

Section Hall.
Variable G : sgraph.
Implicit Types (x y s : G) (A B X S : {set G}).

Lemma deg_le x : #|N(x)| <= Delta G.
Proof. exact: (@leq_bigmax G (fun x : G => #|N(x)|) x). Qed.

(** The vertices of maximum degree. *)
Definition full x : bool := #|N(x)| == Delta G.

Lemma card_neighI x A : #|N(x) :&: A| = \sum_(y in A) (x -- y).
Proof.
rewrite -sum1_card [RHS]big_mkcond /= [LHS]big_mkcond /=; apply: eq_bigr => y _.
by rewrite !inE andbC; case: (y \in A); case: (x -- y).
Qed.

(** Double counting of the edges between [A] and [B]. *)
Lemma sum_neighI A B : \sum_(x in A) #|N(x) :&: B| = \sum_(y in B) #|N(y) :&: A|.
Proof.
under eq_bigr do rewrite card_neighI; rewrite exchange_big; apply: eq_bigr => y _.
by rewrite card_neighI; apply: eq_bigr => x _; rewrite sg_sym.
Qed.

Lemma full_matching X : 0 < Delta G -> {subset X <= full} ->
  exists p : G -> G, {in X, forall s, s -- p s} /\ {in X &, injective p}.
Proof.
move=> D0 Xfull.
pose H := DiGraph (fun u v : G + G => if (u, v) is (inl x, inr y) then (x \in X) && x -- y
                                    else false).
pose A : {set H} := [set u | if u is inl x then x \in X else false].
have [||M [[adjM disM] AM]] := @diHall H A.
- by move=> [x|x] [y|y] //=; rewrite !inE => /andP[->].
- move=> T TA; pose Y := [set x | (inl x : H) \in T].
  have -> : T = inl @: Y.
    apply/setP => -[x|y]; first by rewrite (mem_imset _ _ (@inl_inj G G)) inE.
    by apply/idP/imsetP => [/(subsetP TA)|[]//]; rewrite inE.
  have YX : Y \subset X by apply/subsetP => x; rewrite inE => /(subsetP TA); rewrite inE.
  have NY : inr @: NS(Y) \subset NS(inl @: Y : {set H}).
    apply/subsetP => _ /imsetP[y /bigcupP[x xY xy] ->]; rewrite inE in xy.
    apply/bigcupP; exists (inl x); first exact: imset_f.
    by rewrite inE /edge_rel /= xy (subsetP YX).
  apply: leq_trans (subset_leq_card NY).
  rewrite (card_imset _ (@inl_inj G G)) (card_imset _ (@inr_inj G G)).
  rewrite -(leq_pmul2r D0) -!sum_nat_const.
  have -> : \sum_(x in Y) Delta G = \sum_(x in Y) #|N(x) :&: NS(Y)|.
    apply: eq_bigr => x xY; have /eqP <- := Xfull x (subsetP YX x xY).
    by rewrite (setIidPl (opn_sub_opns xY)).
  rewrite sum_neighI; apply: leq_sum => y _.
  exact: leq_trans (subset_leq_card (subsetIl _ _)) (deg_le y).
have [x|p pM] := fin_all_exists (P := fun x y => (x \in X) ==> ((inl x, inr y) \in M)).
  case: (boolP (x \in X)) => xX; last by exists x.
  have : (inl x : H) \in A by rewrite inE.
  rewrite AM => /imsetP[[u [z|y]] uM /= eu]; have := adjM _ uM; rewrite -eu //=.
  by exists y; rewrite eu.
exists p; split=> [s sX|s s' sX s'X e].
  by have /andP[] := adjM _ (implyP (pM s) sX).
have := disM _ _ (implyP (pM s) sX) (implyP (pM s') s'X) (inr (p s)).
by rewrite /= e !inE !eqxx !orbT => /(_ isT isT)[].
Qed.

(** Parents: [f x] is a neighbour of [x] in [S], and [f] inverts [p] on [X]. *)
Lemma parent_ex S X (p : G -> G) : maxset (@stable G) S -> X \subset S ->
  {in X, forall s, s -- p s} -> {in X &, injective p} ->
  exists f : G -> G, [/\ forall x, x \notin S -> f x \in S,
    forall x, x \notin S -> x -- f x & {in X, forall s, f (p s) = s}].
Proof.
move=> /maximal_st_iff_st_dom[/stableP stS /dominatingP domS] XS pN pinj.
have pS s : s \in X -> p s \notin S.
  by move=> sX; apply: contraTN (pN s sX) => psS; apply: stS; rewrite // (subsetP XS).
pose P x y := [&& y \in S, x -- y & [forall s in X, (p s == x) ==> (y == s)]].
have [x|f fP] := fin_all_exists (P := fun x y => (x \notin S) ==> P x y).
  case: (boolP (x \in S)) => /= xS; first by exists x.
  case: (pickP [pred s in X | p s == x]) => [s /andP[sX /eqP psx]|none].
    exists s; rewrite /P (subsetP XS) //= -psx sg_sym pN //=.
    by apply/forall_inP => s' s'X; apply/implyP => /eqP/pinj ->.
  have [s sS xs] := domS x xS; exists s; rewrite /P sS sg_sym xs /=.
  by apply/forall_inP => s' s'X; have := none s'; rewrite /= s'X /= => ->.
exists f; split=> [x /(implyP (fP x)) /and3P[]//|x /(implyP (fP x)) /and3P[]//|s sX].
by have /(implyP (fP (p s)))/and3P[_ _ /forall_inP/(_ s sX)] := pS s sX; rewrite eqxx => /eqP.
Qed.

End Hall.
