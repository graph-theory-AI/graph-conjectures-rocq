(** * The colouring of [G^(3/3)] with [2 Delta G + 1] colours

The colours are [None] and [Some (i, j)] for [i : bool] and [j : 'I_(Delta G)]: [None] is for
the star arcs, and the palette [pal i] is for the arcs of direction [i] and for the branches of
type [i], with one reserved colour [res i] for the branches in [S].  The vertices of the
3-subdivision are coloured greedily from their lists [L] in the order of a rank [rk]: first the
branches, then the arcs of each direction by their tails in the order of the direction, the
good arcs of a tail after its other arcs (the star arcs have their own colour).  Each vertex has
fewer earlier neighbours with a common colour than colours in its list:
- a branch in [S]: none (its neighbours outside [S] avoid the reserved colour);
- a branch [v] outside [S]: at most [Delta G - 2], its neighbours outside [S] of the same type
  (not [f v], nor the witness of [v] if [v] is full);
- a star arc: none (two star arcs are never in conflict);
- another arc [t -> h] of direction [i]: the branches [t] and [h] if their type is [i], and the
  arcs of [D t i] except itself (and except the good arcs of [t] if it is not good). *)

From GraphTheory Require Import preliminaries digraph sgraph dom coloring.
From GC.GraphLib Require Import chromatic.
From GC.homomorphism.OPG_fractional_power_chromatic_3_3_2_delta
  Require Import arcs hall order.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma double_lt k k' (g g' : bool) : k < k' -> k.*2 + g < k'.*2 + g'.
Proof.
move=> kk'; apply: leq_trans (leq_addr _ _); apply: leq_trans (_ : k.+1.*2 <= _).
  by rewrite doubleS addnC; case: g; rewrite ?ltnSn // ltnW.
by rewrite leq_double.
Qed.

Section Coloring.
Variables (G : sgraph) (S : {set G}) (p f : G -> G) (tau : G -> bool).
Implicit Types (t h u v w x : G) (a b y z : subdivision G 3) (i : bool).

Let Sf := [set s in S | full s].

Hypothesis D2 : 1 < Delta G.
Hypothesis stS : stable S.
Hypothesis pN : {in Sf, forall s, s -- p s}.
Hypothesis fS : forall x, x \notin S -> f x \in S.
Hypothesis fN : forall x, x \notin S -> x -- f x.
Hypothesis fp : {in Sf, forall s, f (p s) = s}.
Hypothesis T1 : {in Sf, forall s, tau s = tau (p s)}.
Hypothesis T2 : forall x, x \notin S -> full x ->
  exists2 w, x -- w & (w != f x) && (tau w != tau x).

Let n := #|G|.
Let dir := dir S tau.
Let key := key S tau.
Let star := star S f.
Let good := good S tau.
Let D := D S f tau.

(** ** Colours and lists *)

Abbreviation C := (option (bool * 'I_(Delta G)))%type.

Definition res i : C := Some (i, Ordinal (ltnW D2)).

Definition pal i : {set C} := [set Some (i, j) | j in [set: 'I_(Delta G)]].

(** The class of the list of [z]: [None] for the star arcs, the palette otherwise. *)
Definition col z : option bool :=
  if isarc z then (if star z then None else Some (dir z)) else Some (tau (tl z)).

Definition cls (o : option bool) : {set C} := if o is Some i then pal i else [set None].

Definition L z : {set C} :=
  if isarc z then cls (col z)
  else if tl z \in S then [set res (tau (tl z))] else pal (tau (tl z)) :\ res (tau (tl z)).

Lemma L_branch v :
  L (inl v) = if v \in S then [set res (tau v)] else pal (tau v) :\ res (tau v).
Proof. by []. Qed.

Lemma L_arc z : isarc z -> L z = cls (col z).
Proof. by rewrite /L => ->. Qed.

Lemma res_pal i : res i \in pal i.
Proof. exact: imset_f. Qed.

Lemma card_pal i : #|pal i| = Delta G.
Proof. by rewrite card_imset ?cardsT ?card_ord // => j j' [->]. Qed.

Lemma card_palD i : #|pal i :\ res i|.+1 = Delta G.
Proof. by have := cardsD1 (res i) (pal i); rewrite res_pal card_pal => e; exact: esym e. Qed.

Lemma L_cls z : L z \subset cls (col z).
Proof.
rewrite /L /col; case: (isarc z) => //; case: ifP => _; last exact: subsetDl.
by rewrite sub1set res_pal.
Qed.

Lemma meet_col y z : ~~ [disjoint L y & L z] -> col y = col z.
Proof.
apply: contraNeq => neq; apply: disjointWl (L_cls y) _; apply: disjointWr (L_cls z) _.
case: (col y) (col z) neq => [i|] [j|] //= ij.
- apply/disjointP => _ /imsetP[k _ ->] /imsetP[k' _ [ik _]].
  by rewrite ik eqxx in ij.
- by rewrite disjoint_sym disjoints1; apply/imsetP => -[].
- by rewrite disjoints1; apply/imsetP => -[].
Qed.

(** A branch in [S] and a branch outside [S] have disjoint lists. *)
Lemma meet_SR u v : u \in S -> v \notin S ->
  [disjoint L (inl u) & L (inl v)].
Proof.
move=> uS vS; rewrite !L_branch uS (negbTE vS) disjoints1 !inE negb_and negbK.
case: (eqVneq (tau u) (tau v)) => [->|uv]; first by rewrite eqxx.
by apply/orP; right; apply/imsetP => -[j _ [e _]]; rewrite e eqxx in uv.
Qed.

(** ** Ranks *)

Definition rk z : nat :=
  if isarc z then
    (if star z then 0 else ((key (tl z) (dir z)).*2 + good z).+1 * n + enum_rank (hd z))
  else enum_rank (tl z).

Lemma rk_branch z : ~~ isarc z -> rk z < n.
Proof. by rewrite /rk => /negbTE->. Qed.

Lemma rk_arc z : isarc z -> ~~ star z -> n <= rk z.
Proof.
by rewrite /rk => -> /negbTE->; apply: leq_trans (leq_addr _ _); rewrite mulSn leq_addr.
Qed.

Lemma rk_ltE a b : isarc a -> ~~ star a -> isarc b -> ~~ star b ->
  (rk a < rk b) =
  (((key (tl a) (dir a)).*2 + good a < (key (tl b) (dir b)).*2 + good b) ||
   ((key (tl a) (dir a)).*2 + good a == (key (tl b) (dir b)).*2 + good b) &&
   (enum_rank (hd a) < enum_rank (hd b))).
Proof. by rewrite /rk => -> /negbTE-> -> /negbTE->; rewrite ltn_lex. Qed.

(** ** Counting the earlier neighbours *)

Let earlier := earlier_neighbors (G := fractional_power G 3 3) L rk.

Lemma earlierP z y : y \in earlier z ->
  [/\ conflict z y, rk y < rk z, col y = col z & ~~ [disjoint L z & L y]].
Proof.
rewrite inE => /andP[yz /andP[lt dis]]; split=> //.
- by rewrite conflict_sym; apply: conflict_frac.
- by apply/esym/meet_col.
Qed.

Lemma col_some y i : col y = Some i -> ~~ star y /\ (if isarc y then dir y else tau (tl y)) = i.
Proof.
rewrite /col; case: (boolP (isarc y)) => yA; first by case: ifP => // _ [->].
by case=> ->; rewrite /star /order.star (negbTE yA).
Qed.

(** The earlier neighbours of a branch are branches. *)
Lemma earlier_branch v y : y \in earlier (inl v) -> ~~ isarc y.
Proof.
case/earlierP=> _ lt cl _; have [yS _] := col_some cl; apply: contraTN lt => yA.
by rewrite -leqNgt (leq_trans (ltnW (rk_branch (isT : ~~ isarc (inl v)))) (rk_arc yA yS)).
Qed.

Lemma earlier_S v : v \in S -> #|earlier (inl v)| < #|L (inl v)|.
Proof.
move=> vS; suff -> : earlier (inl v) = set0 by rewrite cards0 L_branch vS cards1.
apply/eqP; rewrite -subset0; apply/subsetP => y ey; have yA := earlier_branch ey.
case/earlierP: ey; rewrite [y]branchE // conflict_bb => vy _ _.
case: (boolP (tl y \in S)) => [yS|/(meet_SR vS) ->//].
by rewrite (negbTE (stS' stS vS yS)) in vy.
Qed.

Lemma earlier_R v : v \notin S -> #|earlier (inl v)| < #|L (inl v)|.
Proof.
move=> vS; rewrite L_branch (negbTE vS) -ltnS card_palD.
pose R := N(v) :&: [set u | (u \notin S) && (tau u == tau v)].
have sub : earlier (inl v) \subset inl @: R.
  apply/subsetP => y ey; have yA := earlier_branch ey.
  case/earlierP: ey => cf _ cl dis; have [_ ty] := col_some cl; rewrite (negbTE yA) in ty.
  move: cf dis; rewrite [y]branchE // conflict_bb => vy dis.
  apply: imset_f; rewrite !inE vy ty eqxx andbT.
  by apply: contraNN dis => yS'; rewrite disjoint_sym meet_SR.
suff : #|R|.+2 <= Delta G.
  by apply: leq_trans; rewrite !ltnS (leq_trans (subset_leq_card sub)) ?leq_imset_card.
have RN u : u \in R -> u \in N(v) :\ f v.
  rewrite !inE => /andP[vu /andP[uS _]]; rewrite vu andbT.
  by apply: contraNneq uS => ->; apply: fS.
have Nf := cardsD1 (f v) (N(v)); rewrite in_opn fN // add1n in Nf.
case: (boolP (full v)) => fv; last first.
  apply: leq_trans (_ : #|N(v)|.+1 <= _); last by rewrite ltn_neqAle fv deg_le.
  by rewrite Nf !ltnS; apply/subset_leq_card/subsetP.
have [w vw /andP[wf tw]] := T2 vS fv.
have wN : w \in N(v) :\ f v by rewrite !inE wf vw.
rewrite -(eqP fv) Nf (cardsD1 w (N(v) :\ f v)) wN add1n !ltnS subset_leq_card //.
apply/subsetP => u uR; rewrite in_setD1 RN // andbT.
by apply: contraTneq uR => ->; rewrite !inE (negbTE tw) !andbF.
Qed.

Lemma earlier_star z : star z -> #|earlier z| < #|L z|.
Proof.
move=> zS; have zA : isarc z by case/andP: zS => /andP[].
suff -> : earlier z = set0 by rewrite cards0 L_arc // /col zA zS cards1.
apply/eqP; rewrite -subset0; apply/subsetP => y /earlierP[cf lt cl _].
have yS : star y.
  move: cl; rewrite /col zA zS; case: (boolP (isarc y)) => // yA.
  by case: ifP.
by rewrite (star_conflict fS zS yS cf) ltnn in lt.
Qed.

Lemma card_tau x i : #|[set u | (u == x) && (tau u == i)]| <= (tau x == i).
Proof.
case: (eqVneq (tau x) i) => [<-|txb].
  apply: (@leq_trans #|[set x]|); last by rewrite cards1.
  by apply/subset_leq_card/subsetP => u; rewrite !inE => /andP[].
rewrite leqn0 cards_eq0; apply/eqP/setP => u; rewrite !inE.
by case: eqP => // ->; rewrite (negbTE txb).
Qed.

Lemma earlier_arc z : isarc z -> ~~ star z -> #|earlier z| < #|L z|.
Proof.
move=> zA zS; have cz : col z = Some (dir z) by rewrite /col zA (negbTE zS).
rewrite L_arc // cz card_pal.
pose U1 := [set u | (u == tl z) && (tau u == dir z)] :|: [set u | (u == hd z) && (tau u == dir z)].
pose X := [set b | [&& ~~ good z, good b & tl b == tl z]].
pose U2 := D (tl z) (dir z) :\ z :\: X.
have zD : z \in D (tl z) (dir z) by rewrite !inE zA !eqxx zS.
have late y : isarc y -> ~~ star y -> dir y = dir z -> rk y < rk z ->
    (hd z != tl y) && (y \notin X).
  move=> yA yS dy lt; apply/andP; split.
    apply: contraTneq lt => e; rewrite -leqNgt ltnW // rk_ltE // dy -e double_lt //.
    exact: key_lt.
  apply: contraTN lt => /[!inE] /and3P[gz gy ty]; rewrite -leqNgt ltnW // rk_ltE // dy (eqP ty).
  by rewrite (negbTE gz) gy addn0 addn1 ltnSn.
have sub : earlier z \subset inl @: U1 :|: U2.
  apply/subsetP => y /earlierP[cf lt cl dis]; rewrite cz in cl; have [yS dy] := col_some cl.
  case: (boolP (isarc y)) => yA; rewrite ?yA in dy; rewrite inE; apply/orP; [right|left].
    have /andP[hy nX] := late y yA yS dy lt.
    move: cf; rewrite conflict_aa // (negbTE hy) orFb => ty.
    rewrite /U2 in_setD nX andTb in_setD1.
    apply/andP; split; first by apply: contraTneq lt => ->; rewrite ltnn.
    rewrite /D /order.D in_set /Darcs in_set yA andTb; apply/andP; split; last exact: yS.
    apply/andP; split; first exact/eqP.
    by case/orP: ty => [/eqP->|->]; rewrite ?eqxx ?orbT.
  move: cf; rewrite [y]branchE // conflict_ab // => ty; apply: imset_f.
  rewrite /U1 !in_set; rewrite (negbTE yA) in dy.
  have dy' : tau (tl y) = dir z := dy.
  by rewrite dy' eqxx !andbT.
apply: leq_ltn_trans (subset_leq_card sub) _; apply: leq_ltn_trans (leq_card_setU _ _) _.
rewrite (card_imset _ (@inl_inj _ _)).
have cU1 : #|U1| <= (tau (tl z) == dir z) + (tau (hd z) == dir z).
  by apply: leq_trans (leq_card_setU _ _) _; apply: leq_add; apply: card_tau.
have U2D : #|U2| < #|D (tl z) (dir z)|.
  by apply: leq_ltn_trans (subset_leq_card (subsetDl _ _)) _; rewrite [X in _ < X](cardsD1 z) zD.
apply: leq_ltn_trans (leq_add cU1 (leqnn _)) _.
have cD := card_D stS pN fS fN fp T1 (tl z) (dir z).
case: (boolP (good z)) => gz.
  have -> : (tau (hd z) == dir z) = false by apply/negbTE.
  by rewrite addn0 addnC -addSn; apply: leq_trans cD; rewrite leq_add2r.
have /norP[tS /negbNE tt] : ~~ ((tl z \in S) || (tau (tl z) != dir z)).
  by apply: contra gz; apply: good_auto.
have th : tau (hd z) == dir z by move: gz; rewrite negbK.
rewrite tt th.
have DN := card_D_relief stS pN fS fN fp T1 (eqP tt) (or_introl tS).
have {}DN := leq_trans DN (card_Darcs _ _ _ _).
have Nd := deg_le (tl z).
case: (boolP (full (tl z))) => ft.
  have [b [bA tb bS db gb]] := witness_arc T2 tS ft.
  have bD : b \in D (tl z) (dir z) :\ z.
    rewrite in_setD1; apply/andP; split; first by apply: contraNneq gz => <-.
    rewrite /D /order.D in_set /Darcs in_set bA andTb; apply/andP; split; last exact: bS.
    by rewrite db (eqP tt) eqxx tb eqxx.
  have sub2 : U2 \subset D (tl z) (dir z) :\ z :\ b.
    apply/subsetP => y; rewrite /U2 in_setD => /andP[yX yD]; rewrite in_setD1 yD andbT.
    apply: contraNneq yX => ->; rewrite in_set.
    by apply/and3P; split; [exact: gz | exact: gb | rewrite tb].
  have U2D' : #|U2|.+2 <= #|D (tl z) (dir z)|.
    by rewrite (cardsD1 z (D _ _)) zD (cardsD1 b (_ :\ z)) bD !add1n !ltnS subset_leq_card.
  by apply: leq_trans Nd; apply: leq_trans DN.
have Nd' : #|N(tl z)| < Delta G by rewrite ltn_neqAle ft Nd.
by apply: leq_trans Nd'; rewrite ltnS; apply: leq_trans DN.
Qed.

(** ** The colouring *)

Lemma rk_disj (x y : fractional_power G 3 3) : x -- y -> rk x = rk y -> [disjoint L x & L y].
Proof.
move=> xy e; rewrite -[[disjoint _ & _]]negbK; apply/negP => dis; have cl := meet_col dis.
have nxy := sg_edgeNeq xy; suff exy : x = y by rewrite exy eqxx in nxy.
have cf := conflict_frac xy.
have arc_br a b : isarc a -> ~~ isarc b -> col a = col b -> rk a = rk b -> False.
  move=> aA bA c r; have cb : col b = Some (tau (tl b)) by rewrite /col (negbTE bA).
  have [aS _] := col_some (etrans c cb).
  by have := rk_arc aA aS; rewrite r leqNgt rk_branch.
case: (boolP (isarc x)) => xA; case: (boolP (isarc y)) => yA.
- case: (boolP (star x)) => xS.
    move: cl; rewrite /col xA yA xS; case: ifP => // yS _.
    exact: (star_conflict fS xS yS cf).
  move: cl; rewrite /col xA yA (negbTE xS); case: ifP => // yS [dxy]; move/negbT: yS => yS.
  move: e; rewrite /rk xA yA (negbTE xS) (negbTE yS).
  case/eq_lex; [exact: ltn_ord | exact: ltn_ord | move=> /eqP; rewrite eqSS => /eqP kk hh].
  have := congr1 half kk; rewrite ![_.*2 + _]addnC !half_bit_double dxy => /key_inj tt.
  by apply: arc_inj => //; apply: enum_rank_inj; apply: val_inj.
- by case: (arc_br _ _ xA yA cl e).
- by case: (arc_br _ _ yA xA (esym cl) (esym e)).
move: e; rewrite /rk (negbTE xA) (negbTE yA) => /val_inj/enum_rank_inj e.
by rewrite [x]branchE // [y]branchE // e.
Qed.

Lemma earlier_all (x : fractional_power G 3 3) : #|earlier x| < #|L x|.
Proof.
case: (boolP (isarc x)) => xA.
  by case: (boolP (star x)) => xS; [apply: earlier_star | apply: earlier_arc].
rewrite [x]branchE //; case: (boolP (tl x \in S)); [exact: earlier_S | exact: earlier_R].
Qed.

Lemma coloring_bound : χ([set: fractional_power G 3 3]) <= 2 * Delta G + 1.
Proof.
have [g [_ gP]] := rank_list_coloring rk_disj earlier_all.
have cC : #|{: C}| = 2 * Delta G + 1.
  by rewrite card_option card_prod card_bool card_ord addn1.
rewrite -cC; apply/chi_leP; exists (fun z : fractional_power G 3 3 => enum_rank (g z)).
by apply/proper_coloringP => y z yz; rewrite (inj_eq enum_rank_inj) gP.
Qed.

End Coloring.
