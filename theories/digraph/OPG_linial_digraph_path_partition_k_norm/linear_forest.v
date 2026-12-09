(** * Path partitions from matchings

Let [f] be a function on the vertices of a digraph [D] and [k > 0].  A matching [M] between two
copies of the vertices, with weight [k.-1] on the pairs [(v, v)] and [k] on the arcs [u -- v]
with [f v < f u] ([lwt]), gives a path partition [Q] of [D] with
[dipath_knorm k Q + w(M) <= k |D|] ([matching_dipath_partition]).

The arcs [N] of [M] form vertex-disjoint paths (they decrease [f]): [Q] is the list of the
orbits of the successor function of [N], from the vertices without predecessor.  There are
[|D| - |N|] such paths, each of [k]-norm at most [k], and the vertices [v] with [(v, v)] in [M]
are paths of [k]-norm 1. *)

From GraphTheory Require Import preliminaries digraph.
From GC.GraphLib Require Import misc(sum_mem, sum_support) konig digraph(upward_ind).
From GC.digraph.OPG_linial_digraph_path_partition_k_norm Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation dipath_partition := main.dipath_partition.
Abbreviation dipath_knorm := main.dipath_knorm.

(** A path without repetition of [e] whose distinct consecutive vertices are related by [e']. *)
Lemma path_uniq_sub (T : eqType) (e e' : rel T) x s :
  (forall a b, a != b -> e a b -> e' a b) -> path e x s -> uniq (x :: s) -> path e' x s.
Proof.
move=> ee'; elim: s x => //= y s IH x /andP[exy pth] /andP[xys uq].
by rewrite ee' ?IH //; apply: contraNneq xys => ->; rewrite mem_head.
Qed.

(** At most one element of a list without repetition satisfies [P]. *)
Lemma count_le1 (T : eqType) (P : pred T) s :
  uniq s -> {in s &, forall x y, P x -> P y -> x = y} -> count P s <= 1.
Proof.
elim: s => //= x s IH /andP[xs uq] inj; case Px: (P x) => /=; last first.
  by apply: IH => // y z ys zs; apply: inj; rewrite inE ?ys ?zs orbT.
rewrite ltnS leqNgt -has_count; apply/hasP => -[y ys Py]; move: xs.
by rewrite (inj x y) ?mem_head ?inE ?ys ?orbT.
Qed.

Section LinearForest.
Variables (D : diGraph) (f : D -> nat) (k : nat).
Hypothesis k_gt0 : 0 < k.

(** The weights. *)
Definition lwt (u v : D) : nat :=
  if u == v then k.-1 else if (u -- v) && (f v < f u) then k else 0.

Variable M : {set D * D}.
Hypothesis mM : bimatching (fun _ _ => true) M.

(** The arcs of [M], its diagonal pairs and their vertices. *)
Let N := [set e in M | (e.1 -- e.2) && (f e.2 < f e.1)].
Let Md := [set e in M | e.1 == e.2].
Let I := [set e.1 | e in Md].
(** Successor and predecessor along [N] (a vertex is its own successor if it has none). *)
Let succ v := if [pick y | (v, y) \in N] is Some y then y else v.
Let pred v := if [pick u | (u, v) \in N] is Some u then u else v.
(** The vertices without predecessor, and the paths that start at them. *)
Let S := ~: (snd @: N).
Let Q := [seq (s, traject succ (succ s) (order succ s).-1) | s <- enum S].

Lemma matching_dipath_partition : exists Q : seq (D * seq D),
  dipath_partition Q /\ dipath_knorm k Q + \sum_(e in M) lwt e.1 e.2 <= k * #|D|.
Proof.
exists Q.
have /bimatchingP[_ h2 h3] := mM.
have NM : N \subset M by apply/subsetP => e; rewrite inE => /andP[].
have succP v y : (v, y) \in N -> succ v = y.
  move=> vy; rewrite /succ; case: pickP => [y' vy'|/(_ y)]; last by rewrite vy.
  by have [] := h2 _ _ (subsetP NM _ vy') (subsetP NM _ vy) erefl.
have predP u v : (u, v) \in N -> pred v = u.
  move=> uv; rewrite /pred; case: pickP => [u' u'v|/(_ u)]; last by rewrite uv.
  by have [] := h3 _ _ (subsetP NM _ u'v) (subsetP NM _ uv) erefl.
have succN v : succ v != v -> (v, succ v) \in N.
  by rewrite /succ; case: pickP => [y vy|_]; rewrite ?eqxx.
have predS s : s \in S -> pred s = s.
  rewrite /pred inE; case: pickP => // u us /imsetP[]; by exists (u, s).
have orbitE s : s :: traject succ (succ s) (order succ s).-1 = orbit succ s.
  by rewrite /orbit -orderSpred.
have IM v : v \in I -> (v, v) \in M.
  by case/imsetP => -[x y]; rewrite inE /= => /andP[xyM /eqP exy] ->; rewrite {2}exy.
have IS : I \subset S.
  apply/subsetP => v /IM vvM; rewrite inE; apply/imsetP => -[[u v'] uvN /= vv'].
  move: uvN; rewrite inE /= -vv' => /andP[uvM /andP[_ lt]].
  by have [eu] := h3 _ _ uvM vvM erefl; rewrite eu ltnn in lt.
have Ifix v : v \in I -> succ v = v.
  move=> /IM vvM; apply/eqP; apply: contraT => neq; move: (succN _ neq).
  by rewrite inE => /andP[vM _]; have [/eqP] := h2 _ _ vM vvM erefl; rewrite (negbTE neq).
split.
  apply/and3P; split.
  - apply/allP => _ /mapP[s _ ->]; rewrite /main.dipath /main.seq_simple_path /=.
    have := orbit_uniq succ s; rewrite -orbitE /= => ->; rewrite andbT.
    apply: path_uniq_sub (fpath_traject _ _ _) _; last by rewrite orbitE orbit_uniq.
    move=> a b ab /eqP sab; have := succN a; rewrite sab eq_sym => /(_ ab).
    by rewrite inE => /andP[_ /andP[]].
  - apply/forallP => v; rewrite has_map; apply/hasP.
    elim/(@upward_ind _ f): v => v IH.
    have [vS|] := boolP (v \in S); first by exists v; rewrite /= ?mem_enum // orbitE.
    rewrite inE negbK => /imsetP[[u v'] uvN /= vv']; subst v'.
    have [|s sS us] := IH u; first by move: uvN; rewrite inE => /and3P[].
    by exists s => //; move: us; rewrite /= orbitE -(succP _ _ uvN); apply: mem_orbit.
  - apply/forallP => v; rewrite count_map; apply: count_le1 (enum_uniq _) _.
    have root s : s \in S -> v \in orbit succ s -> exists m, iter m pred v = s.
      move=> sS /trajectP[i _ ->]; elim: i => [|i [m IHm]]; first by exists 0.
      rewrite iterS; have [e|ne] := eqVneq (succ (iter i succ s)) (iter i succ s).
        by rewrite e; exists m.
      by exists m.+1; rewrite iterSr (predP _ _ (succN _ ne)).
    move=> s s'; rewrite !mem_enum /= !orbitE => sS s'S.
    move=> /(root _ sS)[m em] /(root _ s'S)[m' em'].
    by rewrite -(iter_fix m' (predS _ sS)) -{1}em -iterD addnC iterD em' iter_fix ?predS.
have card_snd : #|snd @: N| = #|N|.
  by apply: card_in_imset => e e' eN e'N; apply: h3; apply: (subsetP NM).
have sizeI s : s \in I -> size (orbit succ s) <= 1.
  move=> sI; apply: (@uniq_leq_size _ _ [:: s] (orbit_uniq _ _)) => _ /trajectP[i _ ->].
  by rewrite iter_fix ?Ifix ?mem_head.
have knormQ : dipath_knorm k Q + k.-1 * #|I| <= k * #|S|.
  rewrite /main.dipath_knorm big_map big_enum /= -sum_mem (sum_support (X := S)).
    by apply: subset_trans IS; apply/subsetP => x; rewrite inE lt0b.
  rewrite big_distrr -big_split mulnC -sum_nat_const; apply: leq_sum => s _ /=.
  have := sizeI s; rewrite -orbitE /=; case: (s \in I) => /= [/(_ isT) le1|_].
    rewrite muln1 -[X in _ <= X](prednK k_gt0) -(add1n k.-1) leq_add2r.
    exact: leq_trans (geq_minr _ _) le1.
  by rewrite muln0 addn0 geq_minl.
have MdM : Md \subset M by apply/subsetP => e; rewrite inE => /andP[].
have -> : \sum_(e in M) lwt e.1 e.2 = k * #|N| + k.-1 * #|I|.
  have -> : #|I| = #|Md|.
    by apply: card_in_imset => e e' /(subsetP MdM) eM /(subsetP MdM); apply: h2.
  rewrite -!sum_mem (sum_support (X := M)) ?(sum_support (X := M) (g := fun e => e \in Md)).
  1,2: by apply/subsetP => e; rewrite inE lt0b; apply: subsetP.
  rewrite !big_distrr -big_split; apply: eq_bigr => e eM; rewrite /lwt !inE eM /=.
  case: eqP => [->|_]; first by rewrite ltnn andbF muln0 muln1.
  by case: ifP; rewrite ?muln1 ?muln0 ?addn0.
by rewrite -(cardsC (snd @: N)) card_snd addnCA mulnDr leq_add2l.
Qed.

End LinearForest.
