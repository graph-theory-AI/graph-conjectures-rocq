(** * Linial's inequality for path partitions

For every digraph [D] and [k > 0], some path partition [Q] of [D] and some set [S] of vertices
inducing a [k]-colourable subgraph satisfy [dipath_knorm k Q <= |S|] ([linial]).

A depth-first search forest of [D] ([dfs_forest]) gives an acyclic spanning subdigraph [H]: the
arcs [u -- v] with [f v < f u]; the other arcs of [D] go to ancestors.  Egerváry's theorem
([egervary]), for the weights [k] on the arcs of [H] and [k - 1] on the pairs [(v, v)], gives a
matching, hence a path partition [Q] of [H] ([matching_dipath_partition]), and a cover [(a, b)].
The labels [p v = k - b v] and [q v = min (a v) k] satisfy [p v <= q u] on the arcs of [H],
[p v <= q v + 1] and [dipath_knorm k Q + \sum_v q v <= \sum_v p v].

The vertices with [q v < p v] (then [p v = q v + 1]) split into the colour classes
[{v | q v = i}] ([i < k]), stable in [H].  The set [S] keeps those that have no proper
descendant in the forest in the same class; its colour classes are stable in [D] since the arcs
outside [H] go to ancestors.  Each discarded vertex [u] (of class [i]) is charged to a pair
[(t, i)] with [p t <= i < q t], where [t] is a descendant of [u] and all the vertices strictly
between [u] and [t] have labels at most [i]; hence [u] is determined by [(t, i)].  Counting these
pairs gives [\sum_v p v <= \sum_v q v + |S|] ([sum_p_le]).

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/linial_berge_path_partition_duality/output.md
(gpt-6.2-astra), simplified: the stable-cut certificate is replaced by the labels [p] and [q],
and the charging is done directly on the labels. *)

From GraphTheory Require Import preliminaries digraph sgraph dom coloring.
From GC.GraphLib Require Import misc(sum_mem) konig(egervary) digraph(parent_rel, dfs_forest).
From GC.digraph.OPG_linial_digraph_path_partition_k_norm Require main.
From GC.digraph.OPG_linial_digraph_path_partition_k_norm Require Import linear_forest.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation underlying := main.underlying.

(** The number of integers in [[a, b)]. *)
Lemma sum_interval n a b : b <= n -> \sum_(i < n) ((a <= i) && (i < b)) = b - a.
Proof.
move=> bn; rewrite -[RHS]muln1 -sum_nat_const_nat big_geq_mkord.
rewrite (big_ord_widen_cond _ (fun i => true && (a <= i)) (fun _ => 1) bn).
by rewrite [RHS]big_mkcond; apply: eq_bigr => i _ /=; case: (_ && _).
Qed.

Section Charging.
Variables (D : diGraph) (k : nat) (par : D -> option D) (p q : D -> nat).
Hypothesis pq : forall v, p v <= (q v).+1.
Hypothesis qk : forall v, q v <= k.
Hypothesis parc : forall x y, par y = Some x -> p y <= q x.

(** The parent of [z], or [z] itself for a root. *)
Let up z := odflt z (par z).

(** The vertices with [q v < p v] (then [p v = q v + 1]). *)
Definition top_set : {set D} := [set v | q v < p v].

(** [v] has a proper descendant with the same labels. *)
Definition same_desc v :=
  [exists x, [&& x != v, connect (parent_rel par) v x, p x == p v & q x == q v]].

(** The vertices kept. *)
Definition kept : {set D} := [set v in top_set | ~~ same_desc v].

(** The pairs [(t, i)] with [p t <= i < q t]. *)
Definition gaps : {set D * 'I_k.+1} := [set x : D * 'I_k.+1 | (p x.1 <= x.2) && (x.2 < q x.1)].

Lemma top_setE v : v \in top_set -> p v = (q v).+1.
Proof. by rewrite inE => lt; apply/eqP; rewrite eqn_leq pq. Qed.

Lemma up_iter v x : connect (parent_rel par) v x -> exists n, iter n up x = v.
Proof.
case/connectP => s; elim: s v => [|y s IH] v /=; first by move=> _ ->; exists 0.
case/andP => /eqP vy /IH /[apply] -[n en].
by exists n.+1; rewrite iterS en /up vy.
Qed.

Lemma charge : #|top_set :\: kept| <= #|gaps|.
Proof.
pose low i z := (p z <= i) && (q z <= i).
pose R u (x : D * 'I_k.+1) := [/\ x \in gaps, val x.2 = q u &
  exists2 n, 0 < n & iter n up x.1 = u /\ forall m, 0 < m < n -> low (q u) (iter m up x.1)].
have exR u : exists x, u \in top_set :\: kept -> R u x.
  have [uS|_] := boolP (u \in top_set :\: kept); last by exists (u, ord0).
  move: (uS); rewrite !inE; case/andP=> + uT'; rewrite uT' /= negbK => ndesc.
  have uT : u \in top_set by rewrite inE.
  have pu := top_setE uT; set i := q u in pu *.
  case/existsP: ndesc => x0 /and4P[x0u /up_iter[n0 en0] px0 qx0].
  (* The nearest descendant [x] of [u] with the same labels, at distance [n]. *)
  pose P n := [exists x, [&& x != u, iter n up x == u, p x == p u & q x == q u]].
  have exP : exists n, P n by exists n0; apply/existsP; exists x0; rewrite x0u en0 px0 qx0 eqxx.
  case: (ex_minnP exP) => n /existsP[x /and4P[xu /eqP en /eqP px /eqP qx]] nmin.
  have n_gt0 : 0 < n by rewrite lt0n; apply: contraNneq xu => e0; rewrite -en e0.
  have Pm m : iter m up x = u -> P m.
    by move=> e; apply/existsP; exists x; rewrite xu e px qx !eqxx.
  have upE z : up z = odflt z (par z) by [].
  have genuine m : m < n -> par (iter m up x) = Some (iter m.+1 up x).
    move=> lt; rewrite iterS upE; case E: (par (iter m up x)) => [y|] //=.
    have : n <= m; last by rewrite leqNgt lt.
    apply/nmin/Pm; rewrite -en -(subnK (ltnW lt)) iterD.
    by rewrite [RHS]iter_fix // upE E.
  have pchain m : m < n -> p (iter m up x) <= q (iter m.+1 up x) by move=> /genuine /parc.
  have midS m : 0 < m < n ->
      (iter m up x != u) && ~~ ((p (iter m up x) == p u) && (q (iter m up x) == q u)).
    case/andP=> m0 mn; have zu : iter m up x != u.
      by apply: contraTneq mn => /Pm/nmin; rewrite -leqNgt.
    rewrite zu; apply/negP => /andP[/eqP pz /eqP qz].
    have /nmin : P (n - m).
      by apply/existsP; exists (iter m up x); rewrite zu -iterD subnK ?(ltnW mn) // en pz qz !eqxx.
    by rewrite leqNgt ltn_subrL m0 n_gt0.
  (* The last vertex [t] of the path from [u] to [x] (not [u]) with [i < q t]. *)
  have q1 : i < q (iter 1 up x) by rewrite -pu -px; apply: pchain.
  have n1 : 1 < n.
    rewrite ltn_neqAle n_gt0 andbT; apply: contraTneq q1 => n1.
    by rewrite n1 en ltnn.
  pose PL l := (l < n) && (i < q (iter l up x)).
  have exPL : exists l, PL l by exists 1; rewrite /PL n1 q1.
  have ubPL l : PL l -> l <= n by case/andP => /ltnW.
  have [l /andP[ln ql] lmax] := ex_maxnP exPL ubPL.
  have qle j : l < j < n -> q (iter j up x) <= i.
    case/andP=> lj jn; rewrite leqNgt; apply: contraTN lj => qj.
    by rewrite -leqNgt lmax // /PL jn qj.
  have ik : i < k.+1 by rewrite ltnS qk.
  exists (iter l up x, inord i) => _; split.
  - rewrite inE /= inordK // ql andbT; apply: leq_trans (pchain _ ln) _.
    have [ln'|nl|->] := ltngtP l.+1 n; last by rewrite en.
      by apply: qle; rewrite ltnSn ln'.
    by rewrite ltnS leqNgt ln in nl.
  - exact: inordK.
  exists (n - l); first by rewrite subn_gt0.
  split; first by rewrite -iterD subnK; [exact: ltnW | exact: en].
  move=> m /andP[m0]; rewrite ltn_subRL -iterD => lmn.
  have lml : l < m + l by rewrite -{1}[l]add0n ltn_add2r.
  have mln : m + l < n by rewrite addnC.
  have qz : q (iter (m + l) up x) <= i by apply: qle; rewrite lml mln.
  have /andP[_ ne] := midS (m + l) (introT andP (conj (ltn_addr _ m0) mln)).
  rewrite /low qz andbT leqNgt; apply/negP => lt.
  have pz : p (iter (m + l) up x) = i.+1.
    by apply/eqP; rewrite eqn_leq lt (leq_trans (pq _)).
  have qz' : q (iter (m + l) up x) = i by apply/eqP; rewrite eqn_leq qz -ltnS -pz pq.
  by rewrite pz qz' pu !eqxx in ne.
have [g gR] := fin_all_exists exR.
rewrite -(card_in_imset (f := g)); last first.
  by apply/subset_leq_card/subsetP => _ /imsetP[u /gR[] ? _ _ ->].
move=> u u' /[dup] uS /gR[_ eu [n n0 [en lown]]] /[dup] u'S /gR[_ eu' [n' n0' [en' lown']]] e.
rewrite -e in eu' en' lown'; have equ : q u' = q u by rewrite -eu' eu.
have nlow v : v \in top_set :\: kept -> ~~ low (q v) v.
  by case/setDP => /top_setE pv _; rewrite /low pv ltnn.
have [lt|lt|enn] := ltngtP n n'.
- have := lown' n; rewrite n0 lt en equ => /(_ isT) lw.
  by move: (nlow u uS); rewrite lw.
- have := lown n'; rewrite n0' lt en' -equ => /(_ isT) lw.
  by move: (nlow u' u'S); rewrite lw.
- by rewrite -en -en' enn.
Qed.

Lemma count_gaps : \sum_v p v + #|gaps| <= \sum_v q v + #|top_set|.
Proof.
have -> : #|gaps| = \sum_t (q t - p t).
  rewrite -sum_mem (eq_bigr (fun x => ((x.1, x.2) \in gaps : nat))); first by case.
  rewrite -(pair_bigA _ (fun t i => ((t, i) \in gaps : nat))); apply: eq_bigr => t _.
  by rewrite -(sum_interval (p t) (leqW (qk t))); apply: eq_bigr => i _; rewrite inE.
rewrite -sum_mem -!big_split; apply: leq_sum => v _ /=; rewrite inE.
case: ltnP => [lt|le]; last by rewrite subnKC ?leq_addr.
by rewrite (eqP (ltnW lt : q v - p v == 0)) addn0 addn1.
Qed.

Lemma sum_p_le : \sum_v p v <= \sum_v q v + #|kept|.
Proof.
rewrite -(leq_add2r #|gaps|); apply: leq_trans count_gaps _.
by rewrite -addnA leq_add2l -(cardsID kept top_set) leq_add ?charge ?subset_leq_card ?subsetIr.
Qed.

(** If the arcs outside [H] go to ancestors, the vertices of [kept] with the same labels form a
    stable set of [D]. *)
Lemma kept_stable (f : D -> nat) :
  (forall u v, u -- v -> f v < f u -> p v <= q u) ->
  (forall u v, u -- v -> u != v -> f v < f u \/ connect (parent_rel par) v u) ->
  forall u v, u \in kept -> v \in kept -> q u = q v -> u != v -> ~~ u -- v.
Proof.
move=> arc F2 u v /setIdP[uT _] /setIdP[vT nvd] quv uDv; apply/negP => uv.
have [lt|cvu] := F2 u v uv uDv; first by move: (arc u v uv lt); rewrite quv (top_setE vT) ltnn.
move/negP: nvd; apply; apply/existsP; exists u.
by rewrite uDv cvu (top_setE uT) (top_setE vT) quv !eqxx.
Qed.

End Charging.

Theorem linial (D : diGraph) (k : nat) : 0 < k ->
  exists (Q : seq (D * seq D)) (S : {set underlying D}),
    [/\ dipath_partition Q, χ(S) <= k & dipath_knorm k Q <= #|S|].
Proof.
move=> k_gt0; have [par [f [F1 F2]]] := dfs_forest D.
have [M [a [b [mM cov wM]]]] := egervary (lwt f k).
have [Q [pQ knQ]] := matching_dipath_partition f k_gt0 mM.
pose p v := k - b v; pose q v := minn (a v) k.
have pq v : p v <= (q v).+1.
  have := cov v v; rewrite /lwt eqxx => le.
  rewrite /p /q leq_subLR; case: (leqP k (a v)) => [_|_].
    by rewrite addnS ltnW // ltnS leq_addl.
  by rewrite addnS addnC -[X in X <= _](prednK k_gt0) ltnS.
have qk v : q v <= k by apply: geq_minr.
have arc u v : u -- v -> f v < f u -> p v <= q u.
  move=> uv lt; have := cov u v.
  have uDv : (u == v) = false by apply: contraTF lt => /eqP->; rewrite ltnn.
  by rewrite /lwt uDv uv lt => le; rewrite leq_min leq_subr andbT leq_subLR addnC.
have parc x y : par y = Some x -> p y <= q x by case/F1 => xy lt; apply: arc.
have sums : dipath_knorm k Q + \sum_v q v <= \sum_v p v.
  rewrite -(leq_add2r (\sum_v b v)); apply: (@leq_trans (k * #|D|)).
    apply: leq_trans knQ; rewrite -addnA leq_add2l; apply: leq_trans wM.
    by rewrite leq_add2r; apply: leq_sum => v _; apply: geq_minl.
  rewrite -big_split /= mulnC -sum_nat_const; apply: leq_sum => v _.
  by rewrite /p addnC -leq_subLR.
pose S : {set underlying D} := kept par p q.
pose col (v : underlying D) : 'I_k := insubd (Ordinal k_gt0) (q v).
have colE v : v \in S -> val (col v) = q v.
  by case/setIdP; rewrite inE => lt _; rewrite val_insubd (leq_trans lt (leq_subr _ _)).
exists Q, S; split=> //; last first.
  by have := leq_trans sums (sum_p_le pq qk parc); rewrite addnC leq_add2l.
apply: leq_trans (color_bound (P := preim_partition col S) _) _.
  apply/andP; split; first exact: preim_partitionP.
  apply/forall_inP => _ /imsetP[x xS ->]; apply/stableP => y z.
  rewrite inE => /andP[yS /eqP cy]; rewrite inE => /andP[zS /eqP cz].
  have qyz : q y = q z by rewrite -!colE // -cy -cz.
  apply/negP => /andP[yDz /orP[yz|zy]].
    by move: yz; apply/negP/(kept_stable pq arc F2 yS zS qyz yDz).
  by move: zy; apply/negP/(kept_stable pq arc F2 zS yS (esym qyz)); rewrite eq_sym.
have -> : preim_partition col S = (fun c => [set y in S | c == col y]) @: (col @: S).
  by rewrite -imset_comp.
by apply: leq_trans (leq_imset_card _ _) _; rewrite -[X in _ <= X]card_ord max_card.
Qed.
