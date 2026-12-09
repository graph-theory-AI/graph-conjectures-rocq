(** * Irredundant sets in labelled graphs

Let [S] be an irredundant set.  A vertex of [S] is lonely if it has no neighbour in [S], social
otherwise; every social vertex [v] has a private neighbour [priv v], adjacent to [v] and to no
other vertex of [S], and outside [S].

- If every edge has exactly one end in a set [X], then [#|S| <= α]: the vertices of [S] in [X],
  the lonely vertices and the private neighbours of the other social vertices form a stable set
  ([bipartite_irredundant]).
- In a labelled graph, with [A] the labels of the lonely vertices and [t] the number of social
  vertices, [rho c A + t + rho (- c) A <= 2^(n+1)] ([lonely_rank]): the tensor vectors of the
  social vertices are independent modulo those of the lonely ones (paired with the dual vectors
  of their private neighbours), and all of them are orthogonal to the dual vectors of the lonely
  ones.
- With the weight defect of the lonely labels (shadow.v), this gives [#|S| <= α] when [S] has a
  lonely vertex and the labels 0, 1, 2 have nonempty parts ([lonely_case]).
- Without lonely vertex, [#|S| <= 2^(n+1)], while the labels with first coordinate 0 give
  [α >= 3^n]; this is enough unless [n = 1], where [α <= 3] forces the graph K3 x K3
  ([lonely_free]).
- If some coordinate has no vertex with label 2, the graph is bipartite
  ([labelled_irredundant]). *)

From GraphTheory Require Import digraph sgraph dom coloring.
From GC.packing.AX_direct_product_multipartite_independence_equals_irredundance
  Require Import labelling compression tensor_rank shadow.
From GC.GraphLib Require Import linear_algebra(rank_orth, orth_sum, rank_dual).
From mathcomp Require Import boot algebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.

(** ** Private neighbours *)

Section Private.
Variables (G : sgraph) (S : {set G}).
Hypothesis irrS : irredundant S.

(** The vertices of [S] without neighbour in [S]. *)
Definition lonely := [set v in S | [forall u in S, ~~ (u -- v)]].
Definition social := S :\: lonely.

(** A private neighbour of [v] (chosen when [v] is social). *)
Definition priv v :=
  odflt v [pick p | (v -- p) && [forall u in S, (u != v) ==> ~~ (u -- p) && (u != p)]].

Lemma lonely_sub : lonely \subset S.
Proof. by apply/subsetP => v; rewrite inE => /andP[]. Qed.

Lemma lonelyP a u : a \in lonely -> u \in S -> ~~ (u -- a).
Proof. by rewrite inE => /andP[_ /forall_inP h]; apply: h. Qed.

Lemma card_lonely_social : #|S| = #|lonely| + #|social|.
Proof. by rewrite -(cardsID lonely S) (setIidPr lonely_sub). Qed.

Lemma privP v : v \in social ->
  v -- priv v /\ forall u, u \in S -> u != v -> ~~ (u -- priv v) && (u != priv v).
Proof.
rewrite !inE negb_and => /andP[/orP[/negP//|/forall_inPn[u uS /negPn uv]] vS].
rewrite /priv; case: pickP => [p /andP[vp /forall_inP h]|none].
  by split=> // w wS wv; move/implyP: (h w wS); apply.
have /irredundantP iS := irrS; have /set0Pn[w /privateP[vw wP]] := iS v vS.
have vw' : v -- w.
  move: vw; rewrite /dominates => /orP[/eqP vw|//]; subst w.
  by have := wP u uS; rewrite /dominates uv orbT => /(_ isT) uv'; rewrite uv' sg_irrefl in uv.
have := none w; rewrite vw' /= => /negbT/negP[]; apply/forall_inP => x xS.
apply/implyP => xv; rewrite -negb_or; apply: contra xv => xw; apply/eqP; apply: wP => //.
by rewrite /dominates orbC.
Qed.

Lemma priv_notin v : v \in social -> priv v \notin S.
Proof.
move=> vs; have [vp h] := privP vs; apply/negP => pS.
have pv : priv v != v by rewrite eq_sym (sg_edgeNeq vp).
by have /andP[_] := h _ pS pv; rewrite eqxx.
Qed.

(** A social vertex [u] and another vertex [v] of [S]: [v] and [priv u] form a stable pair. *)
Lemma stable_pair u v : u \in social -> v \in S -> u != v -> 2 <= α([set: G]).
Proof.
move=> us vS uv; have vu : v != u by rewrite eq_sym.
have [up h] := privP us; have /andP[vp vp'] := h v vS vu.
have <- : #|[set v; priv u]| = 2 by rewrite cards2 vp'.
apply: stabset_bound; rewrite in_stabsets subsetT stableEedge /=.
apply/forall_inP => x; rewrite !inE => /orP[] /eqP-> ; apply/forall_inP => y;
  rewrite !inE => /orP[] /eqP->; rewrite ?sg_irrefl //; first by rewrite sg_sym.
Qed.

Lemma small_irredundant : #|S| <= 1 -> #|S| <= α([set: G]).
Proof.
move=> S1; apply: stabset_bound; rewrite in_stabsets subsetT stableEedge.
apply/forall_inP => u uS; apply/forall_inP => v vS; apply/negP => uv.
have : 1 < #|S| by apply/card_gt1P; exists u, v; rewrite uS vS (sg_edgeNeq uv).
by rewrite ltnNge S1.
Qed.

(** ** Graphs with a bipartition *)

Theorem bipartite_irredundant (X : {set G}) :
  (forall u v, u -- v -> (u \in X) != (v \in X)) -> #|S| <= α([set: G]).
Proof.
move=> Xbip; set Y := social :&: ~: X; set I := (S :\: Y) :|: priv @: Y.
have Ys v : v \in Y -> v \in social by rewrite inE => /andP[].
have YS v : v \in Y -> v \in S by move/Ys; rewrite inE => /andP[].
have pX v : v \in Y -> priv v \in X.
  move=> vY; have [vp _] := privP (Ys _ vY); move: (Xbip _ _ vp) vY; rewrite !inE.
  by case: (v \in X); case: (priv v \in X); rewrite ?andbF.
have pinj : {in Y &, injective priv}.
  move=> v w vY wY pvw; apply/eqP; apply: contraTT isT => vw.
  have [vp _] := privP (Ys _ vY); have [_ h] := privP (Ys _ wY).
  by have /andP[] := h _ (YS _ vY) vw; rewrite -pvw vp.
have soc u v : u \in S -> v \in S -> u -- v -> u \in social.
  move=> uS vS uv; rewrite !inE uS andbT /=; apply/forall_inPn; exists v => //.
  by rewrite negbK sg_sym.
have SY u : u \in S :\: Y -> u \in S /\ u \notin Y by rewrite inE andbC => /andP.
have stI : stable I.
  rewrite stableEedge; apply/forall_inP => u uI; apply/forall_inP => v vI.
  case/setUP: uI => [/SY[uS uY]|/imsetP[a aY ->]];
    case/setUP: vI => [/SY[vS vY]|/imsetP[b bY ->]]; apply/negP => uv.
  - have uX : u \in X by move: uY; rewrite inE (soc _ _ uS vS uv) /= inE negbK.
    have vX : v \in X by move: vY; rewrite inE (soc _ _ vS uS) 1?sg_sym //= inE negbK.
    by move: (Xbip _ _ uv); rewrite uX vX.
  - have ub : u != b by apply: contraNneq uY => ->.
    by have [_ h] := privP (Ys _ bY); have /andP[] := h _ uS ub; rewrite uv.
  - have va : v != a by apply: contraNneq vY => ->.
    by have [_ h] := privP (Ys _ aY); have /andP[] := h _ vS va; rewrite sg_sym uv.
  - by move: (Xbip _ _ uv); rewrite !pX.
have dI : (S :\: Y) :&: (priv @: Y) = set0.
  apply/setP => w; rewrite !inE; apply/negP => /andP[/andP[_ wS]].
  by case/imsetP => v vY wv; move: wS; rewrite wv (negbTE (priv_notin (Ys _ vY))).
have -> : #|S| = #|I|.
  rewrite cardsU dI cards0 subn0 (card_in_imset pinj).
  by rewrite -(cardsID Y S) addnC (setIidPr _) //; apply/subsetP => v /YS.
by apply: stabset_bound; rewrite in_stabsets subsetT.
Qed.

End Private.

(** ** Arithmetic *)

Lemma lonely_arith (D a w t r1 r2 : nat) :
  D + w <= a + 2 * r1 -> D + w <= a + 2 * r2 -> r1 + t + r2 <= D -> w + t <= a.
Proof.
move=> h1 h2 h3; set m := minn r1 r2.
have hm : D + w <= a + 2 * m by rewrite /m /minn; case: ltnP.
have hD : 2 * m + t <= D.
  by apply: leq_trans h3; rewrite addnAC leq_add2r mul2n -addnn leq_add ?geq_minl ?geq_minr.
rewrite -(leq_add2l D) addnA; apply: leq_trans (leq_add hm (leqnn t)) _.
by rewrite -addnA addnC leq_add2r.
Qed.

Lemma pow23 m : 2 <= m -> 2 ^ m.+1 <= 3 ^ m.
Proof.
elim: m => [|m IH] //; rewrite leq_eqVlt => /orP[/eqP <-//|]; rewrite ltnS => /IH h.
by rewrite expnS [3 ^ _]expnS leq_mul.
Qed.

Lemma third a b c e : a < 3 -> b < 3 -> c < 3 -> e < 3 -> a != b ->
  c != a -> c != b -> e != a -> e != b -> c = e.
Proof. by case: a b c e => [|[|[|]]] // [|[|[|]]] // [|[|[|]]] // [|[|[|]]]. Qed.

(** ** Labelled graphs *)

Section Labelled.
Variables (G : sgraph) (n k : nat) (lab : G -> label n k) (s : 'I_n.+1 -> nat -> nat).
Hypotheses (lab_adj : forall u v, u -- v = adjQ (lab u) (lab v))
  (lab_card : forall x, #|[set v | lab v == x]| = wlab s x)
  (s_mono : forall j a b, a <= b -> s j b <= s j a).
Local Abbreviation W := (weight_set (wlab s)).
Local Abbreviation d := #|{ffun 'I_n.+1 -> bool}|.

Lemma card_preim (B : {set label n k}) : #|[set v | lab v \in B]| = W B.
Proof.
rewrite /weight_set -(eq_bigr _ (fun x _ => lab_card x)) -sum1_card.
rewrite (partition_big lab (mem B)); first [by move=> v; rewrite inE | idtac].
apply: eq_bigr => x xB; rewrite sum1_card; apply: eq_card => v; rewrite !inE.
by apply: andb_idl => /eqP e; rewrite inE e.
Qed.

(** An independent family of labels gives a stable set of the same weight. *)
Lemma alpha_indep (B : {set label n k}) : indep B -> W B <= α([set: G]).
Proof.
move=> /indepP iB; rewrite -card_preim; apply: stabset_bound; rewrite in_stabsets subsetT.
rewrite stableEedge; apply/forall_inP => u; rewrite inE => uB; apply/forall_inP => v.
by rewrite inE lab_adj => vB; apply: iB.
Qed.

(** [T i] is the number of vertices of the factor [i]. *)
Local Abbreviation T i := (\sum_(b < k.+3) s i b).
Let l0 : 'I_k.+3 := ord0.
Let l1 : 'I_k.+3 := Ordinal (isT : 1 < k.+3).
Let l2 : 'I_k.+3 := Ordinal (isT : 2 < k.+3).

Lemma lab_pos v j : 0 < s j (lab v j).
Proof.
have : 0 < wlab s (lab v) by rewrite -lab_card card_gt0; apply/set0Pn; exists v; rewrite inE.
by rewrite /wlab (bigD1 j) //= muln_gt0 => /andP[].
Qed.

Lemma W_slice j a : W [set x : label n k | x j == a] = \prod_i (if i == j then s j a else T i).
Proof.
have e i : (if i == j then s j a else T i) =
    \sum_b (if i == j then (b == a) * s i b else s i b).
  case: eqP => [->|//].
  by rewrite (bigD1 a) //= eqxx mul1n big1 ?addn0 // => b /negbTE ->.
rewrite (eq_bigr _ (fun i _ => e i)) bigA_distr_bigA /= /weight_set.
rewrite (bigID (fun x : label n k => x j == a) xpredT) /= [X in _ = _ + X]big1 ?addn0.
  by move=> x xa; rewrite (bigD1 j) //= eqxx (negbTE xa).
apply: eq_big => x; first by rewrite inE.
by rewrite inE => /eqP xa; apply: eq_bigr => i _; case: eqP => [->|//]; rewrite xa eqxx mul1n.
Qed.

(** The labels with a given coordinate form an independent family. *)
Lemma alpha_slice j (a : 'I_k.+3) : \prod_i (if i == j then s j a else T i) <= α([set: G]).
Proof.
rewrite -(W_slice j a); apply: alpha_indep; apply/indepP => x y; rewrite !inE => /eqP xa /eqP ya.
by rewrite /adjQ negb_forall; apply/existsP; exists j; rewrite xa ya eqxx.
Qed.

Variable S : {set G}.
Hypothesis irrS : irredundant S.

Theorem lonely_rank (c : 'I_k.+3 -> rat) : injective c ->
  rho c (lab @: lonely S) + #|social S| + rho (fun a => - c a)%R (lab @: lonely S) <= d.
Proof.
move=> ci; set L := lonely S; set M := zspan c (lab @: L).
have soc v : v \in social S -> v \in S by rewrite inE => /andP[].
have Lnadj u a : u \in S -> a \in L -> (z c (lab u) *m (zh c (lab a))^T = 0)%R.
  move=> uS aL; apply/dot0/eqP; rewrite -[_ == _]negbK dot_neq0 // -lab_adj.
  exact: lonelyP aL uS.
have Mv w : w \in social S -> (M *m (zh c (lab (priv S w)))^T = 0)%R.
  move=> ws; apply/sub_kermxP/sumsmx_subP => x /imsetP[a aL ->]; rewrite genmxE.
  apply/sub_kermxP/dot0/eqP; rewrite -[_ == _]negbK dot_neq0 // -lab_adj.
  have aw : a != w by apply: contraTneq ws => <-; rewrite inE aL.
  by have [_ h] := privP irrS ws; have /andP[] := h _ (subsetP (lonely_sub S) _ aL) aw.
have uv v w : v \in social S -> w \in social S ->
    ((z c (lab v) *m (zh c (lab (priv S w)))^T) 0 0 == 0)%R = (v != w).
  move=> vs ws; rewrite -[_ == _]negbK dot_neq0 // -lab_adj; congr negb.
  have [->|vw] := eqVneq v w; first by have [] := privP irrS ws.
  by have [_ h] := privP irrS ws; have /andP[/negbTE] := h _ (soc _ vs) vw.
have := rank_dual Mv uv; rewrite -/(rho c _) => h1.
rewrite -rank_zh; apply: leq_trans (leq_add h1 (leqnn _)) _; rewrite addnC.
apply: rank_orth; rewrite addsmx_sub; apply/andP; split; apply/sumsmx_subP.
  move=> x /imsetP[a aL ->]; rewrite genmxE; apply: orth_sum => y /imsetP[b bL ->].
  exact: Lnadj (subsetP (lonely_sub S) _ aL) bL.
move=> v vs; rewrite genmxE; apply: orth_sum => y /imsetP[b bL ->].
exact: Lnadj (soc _ vs) bL.
Qed.

(** ** The lonely case *)

Let c (a : 'I_k.+3) : rat := a%:R.
Let c_inj : injective c.
Proof. by move=> a b /eqP; rewrite /c Num.Theory.eqr_nat => /eqP/val_inj. Qed.

Theorem lonely_case : (forall j, 0 < s j 2) -> lonely S != set0 -> #|S| <= α([set: G]).
Proof.
move=> s2 Lne; set A := lab @: lonely S.
have Aind : indep A.
  apply/indepP => _ _ /imsetP[a aL ->] /imsetP[b bL ->]; rewrite -lab_adj.
  exact: lonelyP bL (subsetP (lonely_sub S) _ aL).
have Ane : A != set0 by rewrite imset_eq0.
have c'_inj : injective (fun a => - c a)%R by move=> a b /GRing.oppr_inj/c_inj.
have [E1 [E1i h1]] := weight_defect s_mono s2 c_inj (erefl _) Aind Ane.
have [E2 [E2i h2]] := weight_defect s_mono s2 c'_inj (GRing.oppr0 _) Aind Ane.
have cardL : #|lonely S| <= W A.
  by rewrite -card_preim; apply/subset_leq_card/subsetP => v vL; rewrite inE imset_f.
rewrite card_lonely_social; apply: leq_trans (leq_add cardL (leqnn _)) _.
apply: (lonely_arith _ _ (lonely_rank c_inj)).
  by apply: leq_trans h1 _; rewrite leq_add2r alpha_indep.
by apply: leq_trans h2 _; rewrite leq_add2r alpha_indep.
Qed.

(** ** The lonely-free case *)

Section Parts.
Hypothesis s2 : forall j, 0 < s j 2.

Lemma s_pos j b : b <= 2 -> 0 < s j b.
Proof. by move=> b2; apply: leq_trans (s2 j) (s_mono j b2). Qed.

Lemma T_ge j : s j 0 + s j 1 + s j 2 <= T j.
Proof. by rewrite (bigD1 l0) // (bigD1 l1) // (bigD1 l2) //= !addnA leq_addr. Qed.

Lemma alpha3 : 3 ^ n <= α([set: G]).
Proof.
apply: leq_trans (alpha_slice ord0 l0); rewrite (bigD1 ord0) //= -[3 ^ n]mul1n leq_mul ?s_pos //.
have -> : 3 ^ n = \prod_(i < n.+1 | i != ord0) 3 by rewrite prod_nat_const cardC1 card_ord.
apply: leq_prod => i /negbTE ->; apply: leq_trans (T_ge i).
by rewrite -[3]/(1 + 1 + 1) !leq_add ?s_pos.
Qed.

Lemma T_alpha j j' : j != j' -> T j <= α([set: G]).
Proof.
move=> jj; apply: leq_trans (alpha_slice j' l0); rewrite (bigD1 j) //= (negbTE jj) leq_pmulr //.
apply: prodn_gt0 => i; case: (i == j'); first exact: s_pos.
by apply: leq_trans (T_ge i); rewrite !addn_gt0 s_pos.
Qed.

(** If every part sum is at most 3, the labels are injective, with coordinates in {0, 1, 2}. *)
Section Small.
Hypothesis T3 : forall j, T j <= 3.

Lemma small_le1 j b : s j b <= 1.
Proof.
apply: leq_trans (s_mono j (leq0n b)) _; move: (leq_trans (T_ge j) (T3 j)) => h.
by rewrite -(leq_add2r 2); apply: leq_trans h; rewrite -addnA leq_add2l -[2]/(1 + 1) leq_add ?s_pos.
Qed.

Lemma small_lt3 v j : lab v j < 3.
Proof.
rewrite ltnNge; apply/negP => a3; have := T3 j; rewrite (bigD1 (lab v j)) //=.
have ne (b : 'I_k.+3) : b <= 2 -> b != lab v j.
  by move=> b2; apply: contraTneq a3 => <-; rewrite -leqNgt.
rewrite (bigD1 l0) ?ne // (bigD1 l1) ?ne ?andbT // (bigD1 l2) ?ne ?andbT //= !addnA.
move=> /(leq_trans (leq_addr _ _)); apply/negP; rewrite -ltnNge.
have := lab_pos v j; have := s_pos j (isT : 0 <= 2); have := s_pos j (isT : 1 <= 2).
have := s2 j; move: (s j _) (s j 0) (s j 1) (s j 2) => [|?] [|?] [|?] [|?] //.
by rewrite !addnS !addSn.
Qed.

Lemma small_inj u v : lab u = lab v -> u = v.
Proof.
move=> e; have : #|[set w | lab w == lab u]| <= 1.
  rewrite lab_card /wlab; apply: leq_trans (leq_prod (fun i _ => small_le1 i (lab u i))) _.
  by rewrite big1.
by move/card_le1_eqP/(_ u v); rewrite !inE e eqxx => ->.
Qed.

(** With two coordinates, this is the graph K3 x K3 (or a subgraph); a lonely-free irredundant
set has at most 3 vertices: two of its vertices [u], [w] share their first coordinate, and the
private neighbours of the two other vertices then both get the label with the first coordinate of
[u] and the second coordinate distinct from those of [u] and [w]. *)
Lemma K33 (j0 j1 : 'I_n.+1) : (forall i, i = j0 \/ i = j1) -> lonely S = set0 -> #|S| <= 3.
Proof.
move=> cover L0; have SS : social S = S by rewrite /social L0 setD0.
have eqlab (x y : label n k) : x j0 = y j0 -> x j1 = y j1 -> x = y.
  by move=> e0 e1; apply/ffunP => i; case: (cover i) => ->.
have nadj (x y : label n k) : ~~ adjQ x y -> x j0 = y j0 \/ x j1 = y j1.
  by rewrite /adjQ negb_forall => /existsP[i /negPn/eqP]; case: (cover i) => -> e; [left|right].
rewrite leqNgt; apply/negP => S4.
have : ~~ [forall u in S, forall w in S, (lab u j0 == lab w j0) ==> (u == w)].
  apply/negP => /forall_inP h.
  have fi : {in S &, injective (fun v => (inord (lab v j0) : 'I_3))}.
    move=> u w uS wS /(congr1 val) /=; rewrite !inordK ?small_lt3 // => /val_inj e.
    by apply/eqP; move/forall_inP: (h u uS) => /(_ w wS); rewrite e eqxx.
  have := max_card [set (inord (lab v j0) : 'I_3) | v in S].
  by rewrite card_in_imset // card_ord leqNgt S4.
case/forall_inPn => u uS /forall_inPn[w wS]; rewrite negb_imply => /andP[/eqP e0 uw].
have e1 : lab u j1 != lab w j1.
  by apply: contra uw => /eqP e1; rewrite (small_inj (eqlab _ _ e0 e1)).
have key v : v \in S -> v != u -> v != w -> let p := lab (priv S v) in
    [/\ p j0 = lab u j0, p j1 != lab u j1 & p j1 != lab w j1].
  move=> vS vu vw p; have vs : v \in social S by rewrite SS.
  have [_ h] := privP irrS vs; have pS := priv_notin irrS vs.
  have uv : u != v by rewrite eq_sym.
  have wv : w != v by rewrite eq_sym.
  have /andP[up pu] := h u uS uv; have /andP[wp pw] := h w wS wv.
  rewrite lab_adj in up; rewrite lab_adj in wp; rewrite /p.
  have p0 : lab (priv S v) j0 = lab u j0.
    case: (nadj _ _ up) => [<-//|u1]; case: (nadj _ _ wp) => [w0|w1]; first by rewrite -w0 e0.
    by move: e1; rewrite u1 w1 eqxx.
  split=> //; apply/negP => /eqP e; [move: pu | move: pw]; apply/negP/negPn/eqP.
    by apply: small_inj; apply: eqlab.
  by apply: small_inj; apply: eqlab; rewrite -?e0.
have : 1 < #|S :\ u :\ w|.
  move: S4; rewrite (cardsD1 u S) (cardsD1 w (S :\ u)) uS !inE eq_sym uw wS.
  by rewrite /= !add1n !ltnS.
case/card_gt1P => v [v'] []; rewrite !inE => /and3P[vw vu vS] /and3P[v'w v'u v'S] vv'.
have [p0 pu pw] := key v vS vu vw; have [p0' pu' pw'] := key v' v'S v'u v'w.
have e : lab (priv S v) = lab (priv S v').
  apply: eqlab; first by rewrite p0 p0'.
  by apply: val_inj; apply: (third (small_lt3 u j1) (small_lt3 w j1)) => //; apply: small_lt3.
have v's : v' \in social S by rewrite SS.
have vs : v \in social S by rewrite SS.
have [vp' _] := privP irrS v's; have [_ h] := privP irrS vs.
have v'v : v' != v by rewrite eq_sym.
by have /andP[] := h v' v'S v'v; rewrite lab_adj e -lab_adj vp'.
Qed.

End Small.

Theorem lonely_free : lonely S = set0 -> #|S| <= α([set: G]).
Proof.
move=> L0; have SS : social S = S by rewrite /social L0 setD0.
have tS : #|S| <= 2 ^ n.+1.
  have := lonely_rank c_inj; rewrite L0 imset0 !rho_set0 addn0 add0n SS.
  by rewrite card_ffun card_bool card_ord.
have [n2|] := leqP 2 n; first exact: leq_trans tS (leq_trans (pow23 n2) alpha3).
rewrite ltnS leq_eqVlt ltnS leqn0 => /orP[/eqP n1|/eqP n0]; last first.
  move: tS; rewrite n0 leq_eqVlt ltnS => /orP[/eqP S2|]; last exact: small_irredundant.
  have /card_gt1P[u [v [uS vS uv]]] : 1 < #|S| by rewrite S2.
  by rewrite S2; apply: (stable_pair irrS _ vS uv); rewrite SS.
pose j1 : 'I_n.+1 := ord_max.
have cover i : i = ord0 \/ i = j1.
  case: i => [[|m] im]; [left | right]; apply: val_inj => //=.
  by move: im; rewrite n1; case: m.
have j01 : ord0 != j1 by rewrite -val_eqE /= n1.
have [a4|a3] := leqP 4 α([set: G]); first by apply: leq_trans a4; move: tS; rewrite n1.
have j10 : j1 != ord0 by rewrite eq_sym.
have T3 j : T j <= 3.
  rewrite -ltnS; apply: leq_trans a3; rewrite ltnS.
  by case: (cover j) => ->; [exact: T_alpha j01 | exact: T_alpha j10].
by apply: leq_trans (K33 T3 cover L0) _; move: alpha3; rewrite n1.
Qed.

End Parts.

Theorem labelled_irredundant : #|S| <= α([set: G]).
Proof.
have [/forallP s2|/forallPn[j]] := boolP [forall j, 0 < s j 2].
  by have [L0|Lne] := eqVneq (lonely S) set0; [apply: lonely_free | apply: lonely_case].
rewrite lt0n negbK => /eqP sj2.
have lt2 v : lab v j < 2.
  rewrite ltnNge; apply/negP => /(s_mono j) h; have := lab_pos v j.
  by rewrite lt0n -leqn0 (leq_trans h) // sj2.
apply: (bipartite_irredundant irrS (X := [set v | lab v j == ord0])) => u v.
rewrite lab_adj => /forallP/(_ j); rewrite !inE -!val_eqE /=.
move: (lt2 u) (lt2 v).
by case: (nat_of_ord (lab u j)) => [|[|]]; case: (nat_of_ord (lab v j)) => [|[|]].
Qed.

End Labelled.
