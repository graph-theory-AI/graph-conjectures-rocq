(** * A 2-colouring of K_(3l-1) with few monochromatic paths on 2l vertices

Let [l >= 2].  On the vertex set ['I_(3l-1)], let [A] be the [2l] vertices [i < 2l], containing
[x = 0] and [y = 1], and [B] the [l - 1] others.  The red graph [count_graph l] has as edges the
pairs inside [A] except [xy], and the pairs inside [B]; the blue edges (its complement) are the
pairs between [A] and [B], and [xy].  Labelled paths on [2l] vertices, that is, injective
homomorphisms from [path_graph (2l)]:
- red ([count_red]): a red path on [2l > |B|] vertices lies in [A], so it is a permutation of
  [A] in which [x] and [y] are not consecutive: [(2l)! - 2 (2l-1)!] of them;
- blue ([count_blue]): a blue path without the edge [xy] alternates between [A] and [B], so it
  has at most [2|B| + 1 < 2l] vertices; hence it uses [xy], and on both sides of [xy] it
  alternates with one more vertex in [A] than in [B]: it has the form
  [a b ... a b x y b a ... b a] (or with [y x]), with [a] in [A - {x, y}] and [b] in [B]
  ([blue_structure]).  It is determined by the position of the block among [l], its
  orientation, the order of [B] ([(l-1)!]) and an ordered choice of [l - 1] vertices of
  [A - {x, y}]: [2l (2l-2)!] in all.
Both bounds are proved by injective encodings into sets of duplicate-free tuples, counted by
[card_uniq_tuples]; general facts on sequences are in [count_seq.v].
Since [2l (2l-2)! < 2 (2l-1)!] for [l >= 2], there are fewer than [(2l)!] of them in total
([count_bound]), that is, fewer than [(2l)!/2] monochromatic copies of [path_graph (2l)]. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From mathcomp Require Import boot.
From GC.GraphLib Require Import misc(seq_simple_path, seq_simple_pathE, not_sorted_split,
  map_filter_inj, card_ord_range).
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require main.
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require Import paths count_seq.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Red pairs: two vertices on the same side of the partition [{i < 2l}], [{i >= 2l}], other than
    the pair [{0, 1}]. *)
Definition count_rel (l : nat) : rel 'I_(3 * l - 1) :=
  fun i j => ((i < 2 * l) == (j < 2 * l)) && ~~ ((i < 2) && (j < 2)).

(** The red graph. *)
Definition count_graph (l : nat) : sgraph := sgraph_of_rel (@count_rel l).

(** Red and blue adjacency. *)
Lemma count_redE (l : nat) (x y : 'I_(3 * l - 1)) :
  @edge_rel (count_graph l) x y =
  [&& x != y, (x < 2 * l) == (y < 2 * l) & ~~ ((x < 2) && (y < 2))].
Proof. by rewrite /edge_rel /= /count_rel [(y < 2 * l) == _]eq_sym [(y < 2) && _]andbC orbb. Qed.

Lemma count_blueE (l : nat) (x y : 'I_(3 * l - 1)) :
  @edge_rel (compl (count_graph l)) x y =
  (x != y) && (((x < 2 * l) != (y < 2 * l)) || ((x < 2) && (y < 2))).
Proof.
rewrite /edge_rel /= -/(@edge_rel (count_graph l) x y) count_redE.
by case: (x != y); rewrite //= negb_and negbK.
Qed.

Section Count.
Variable l : nat.
Hypothesis l2 : 2 <= l.

Local Abbreviation V := ('I_(3 * l - 1)).

Let l0 : 0 < l. Proof. exact: leq_trans l2. Qed.
Let ll : 2 <= 2 * l. Proof. by rewrite mul2n -addnn (leq_trans l2) ?leq_addl. Qed.
Let lV : 2 * l <= 3 * l - 1.
Proof.
rewrite leq_subRL; try by rewrite muln_gt0 (leq_trans _ l2).
by rewrite [3 * l]mulSn leq_add2r (leq_trans _ l2).
Qed.
Let x0 : V := Ordinal (leq_trans ll lV).

(** The number of vertices in [[a, b)]. *)
Let card_range (a b : nat) : a <= b -> b <= 3 * l - 1 -> #|[pred x : V | a <= x < b]| = b - a.
Proof. exact: card_ord_range. Qed.

Let cardB : #|[pred x : V | 2 * l <= x < 3 * l - 1]| = l.-1.
Proof. by rewrite card_range // subnAC [3 * l]mulSn addnK subn1. Qed.

Let e2l : 2 * l = (l.-1 + l.-1).+2.
Proof. by rewrite -addnS -addSn prednK // addnn mul2n. Qed.

(** *** Red paths *)

(** A red path on [2l] vertices lies in [A]. *)
Lemma red_inA (t : seq V) :
  size t = 2 * l -> seq_simple_path (G := count_graph l) t -> all (fun x : V => x < 2 * l) t.
Proof.
case: t => [|x s] // st /andP[px ut].
have xs : all (fun y : V => (x < 2 * l) == (y < 2 * l)) s.
  apply: (order_path_min (leT := fun u v : V => (u < 2 * l) == (v < 2 * l))).
    by move=> y u v /eqP-> /eqP->.
  by apply: sub_path px => u v; rewrite count_redE => /and3P[].
case Ax: (x < 2 * l); first by rewrite /= Ax; apply: sub_all xs => y /= /eqP<-.
have : all [pred y : V | 2 * l <= y < 3 * l - 1] (x :: s).
  rewrite /= ltn_ord leqNgt Ax; apply/allP => y /(allP xs) /eqP.
  by rewrite Ax /= ltn_ord andbT => /esym/negbT; rewrite -leqNgt.
move=> /allP sA; have := subset_leq_card (introT subsetP sA).
by rewrite (card_uniqP ut) cardB st leqNgt (@leq_trans l) ?ltn_predL ?leq_pmull.
Qed.

(** Red paths: at most the permutations of [A] in which [0] and [1] are not consecutive.  The
    red paths and the permutations of [A] with [0, 1] consecutive (obtained by inserting a
    block [0 1] or [1 0] at one of [2l - 1] positions in a permutation of [A - {0, 1}]) are
    disjoint sets of permutations of [A]. *)
Lemma count_red :
  #|injective_homs (path_graph (2 * l)) (count_graph l)| + 2 * (2 * l - 1)`! <= (2 * l)`!.
Proof.
rewrite card_injective_homs_path ?(leq_trans _ ll) //.
set Red := [set t | _].
pose A := [pred x : V | x < 2 * l]; pose A' := [pred x : V | 2 <= x < 2 * l].
pose K := [pred x : V | x < 2].
pose S := [set t : (2 * l).-tuple V | all A t & uniq t].
pose U2 := [set w : 2.-tuple V | all K w & uniq w].
pose U' := [set u : (2 * l - 2).-tuple V | all A' u & uniq u].
pose D := setX (setX [set: 'I_(2 * l - 1)] U2) U'.
pose ins (d : 'I_(2 * l - 1) * 2.-tuple V * (2 * l - 2).-tuple V) : seq V :=
  take d.1.1 d.2 ++ d.1.2 ++ drop d.1.1 d.2.
pose tins d : (2 * l).-tuple V := insubd [tuple of nseq (2 * l) x0] (ins d).
have tinsE d : val (tins d) = ins d.
  apply: insubdK; rewrite unfold_in /ins !size_cat addnCA -size_cat cat_take_drop.
  by rewrite !size_tuple subnKC.
have RS : Red \subset S.
  apply/subsetP => t; rewrite !inE => pt; rewrite red_inA ?size_tuple //=.
  by move: pt; rewrite seq_simple_pathE => /and3P[].
have KA : subpred K A by move=> x /= /leq_trans; apply.
have DS : tins @: D \subset S.
  apply/subsetP => _ /imsetP[[[p w] u] + ->]; rewrite !inE /= => /and3P[/andP[wK wu] uA uu].
  rewrite tinsE /ins /= (perm_all _ (permEl (perm_catCA _ _ _))).
  rewrite (perm_uniq (permEl (perm_catCA _ _ _))) cat_take_drop all_cat cat_uniq wu uu.
  rewrite (sub_all KA wK) (sub_all _ uA) /=; try by move=> x /andP[].
  rewrite andbT; apply/hasPn => x /(allP uA) /= /andP[x2 _].
  by apply/negP => /(allP wK) /=; rewrite ltnNge x2.
have RD : Red :&: tins @: D = set0.
  apply/setP => t; rewrite !inE; apply/negP => /andP[pt /imsetP[[[p w] u] + tE]].
  rewrite !inE /= => /and3P[/andP[wK _] _ _].
  move: pt; rewrite tE tinsE seq_simple_pathE => /and3P[_ _ /cat_sorted2[_ /cat_sorted2[]]].
  move=> + _; clear tE; case: w wK => -[|w0 [|w1 []]] //= _ /andP[w02 /andP[w12 _]].
  by rewrite count_redE w02 w12 /= !andbF.
have nK (z : seq V) : all A' z -> ~~ has K z.
  by move=> zA; apply/hasPn => x /(allP zA) /andP[x2 _]; rewrite /= ltnNge x2.
have nA' (v : seq V) : all K v -> ~~ has A' v.
  by move=> vK; apply/hasPn => x /(allP vK) /= x2; rewrite ltnNge -ltnS x2.
have fA q (v z : seq V) : all K v -> all A' z -> filter A' (take q z ++ v ++ drop q z) = z.
  move=> /nA' vA zA; rewrite !filter_cat (filter_hasN vA) cat0s -filter_cat cat_take_drop.
  exact/all_filterP.
have fK q (v z : seq V) : all K v -> all A' z -> filter K (take q z ++ v ++ drop q z) = v.
  move=> vK /nK /(hasN_take_drop q) /andP[t0 d0].
  by rewrite !filter_cat (filter_hasN t0) (filter_hasN d0) cats0; apply/all_filterP.
have fi q (v z : seq V) : q <= size z -> all K v -> all A' z -> 0 < size v ->
    find K (take q z ++ v ++ drop q z) = q.
  move=> qz vK /nK /(hasN_take_drop q) /andP[t0 _] v0.
  rewrite find_cat (negPf t0) size_takel // find_cat.
  by case: v vK v0 => [|y v] //= /andP[-> _]; rewrite addn0.
have e21 : (2 * l - 2).+1 = 2 * l - 1 by rewrite -subSn.
have pu (q : 'I_(2 * l - 1)) (z : (2 * l - 2).-tuple V) : q <= size z.
  by rewrite size_tuple -ltnS e21.
have Dinj : {in D &, injective tins}.
  move=> [[p w] u] [[p' w'] u']; rewrite !inE /= => /and3P[/andP[wK _] uA _].
  move=> /and3P[/andP[wK' _] uA' _] /(congr1 val); rewrite !tinsE /ins /= => e.
  have eu : u = u' by apply: val_inj => /=; rewrite -(fA p w u) // e fA.
  have ew : w = w' by apply: val_inj => /=; rewrite -(fK p w u) // e fK.
  have := fi p w u (pu p u) wK uA; rewrite size_tuple e (fi _ _ _ (pu p' u')) ?size_tuple //.
  by move=> /(_ isT) /ord_inj ->; rewrite eu ew.
have cK : #|K| = 2.
  by rewrite (@eq_card _ K [pred x : V | 0 <= x < 2]) // card_range ?(leq_trans ll lV).
have cA : #|A| = 2 * l.
  by rewrite (@eq_card _ A [pred x : V | 0 <= x < 2 * l]) // card_range ?subn0.
have cA' : #|A'| = 2 * l - 2 by rewrite card_range.
have /subset_leq_card : Red :|: tins @: D \subset S by rewrite subUset RS DS.
rewrite cardsU RD cards0 subn0 (card_in_imset Dinj) !cardsX cardsT card_ord.
rewrite !card_uniq_tuples cK cA cA' !ffactnn -e21 [in X in _ -> X]factS.
by move=> h; apply: leq_trans h; rewrite leq_add2l mulnCA mulnA.
Qed.

(** *** Blue paths *)

(** The class of a vertex: whether it is in [{0, 1}], and whether it is in [A]. *)
Definition count_cls (x : V) : bool * bool := (x < 2, x < 2 * l).

(** The classes along a blue path whose vertices [0] and [1] are at positions [2i] and
    [2i + 1]. *)
Definition blue_pattern (i : nat) : seq (bool * bool) :=
  flatten (nseq i [:: (false, true); (false, false)]) ++ [:: (true, true); (true, true)] ++
  flatten (nseq (l.-1 - i) [:: (false, false); (false, true)]).

Lemma count_blue_pattern (c : bool * bool) i : i <= l.-1 ->
  count (pred1 c) (blue_pattern i) = if c.1 then (if c.2 then 2 else 0) else l.-1.
Proof.
move=> il; rewrite !count_cat !count_flatten !map_nseq !sumn_nseq; case: c => [[] []] /=.
all: by rewrite ?mul0n ?mul1n ?add0n ?subnKC.
Qed.

(** The structure of a blue path on [2l] vertices. *)
Lemma blue_structure (t : seq V) :
  size t = 2 * l -> seq_simple_path (G := compl (count_graph l)) t ->
  exists2 i, i <= l.-1 & map count_cls t = blue_pattern i.
Proof.
move=> st; rewrite seq_simple_pathE => /and3P[_ ut bt].
pose A := [pred x : V | x < 2 * l].
have KA (x : V) : x < 2 -> A x by move=> /leq_trans; apply.
have cB : count (predC A) t <= l.-1.
  rewrite -cardB -size_filter -(card_uniqP (filter_uniq _ ut)); apply/subset_leq_card/subsetP.
  by move=> x; rewrite mem_filter !inE /= ltn_ord -leqNgt andbT => /andP[].
have cAB : count A t + count (predC A) t = 2 * l by rewrite count_predC.
have alt (u v : V) :
    @edge_rel (compl (count_graph l)) u v -> ~~ ((u < 2) && (v < 2)) -> alt_rel A u v.
  by rewrite count_blueE /alt_rel => /andP[_ /orP[] // ->].
case: (boolP (sorted [rel u v : V | ~~ (A u && A v)] t)) => [nAA|].
  have : sorted (alt_rel A) t.
    apply: (sub_sorted _ (sorted_and bt nAA)) => u v /andP[uv nuv]; apply: (alt u v uv).
    by apply: contra nuv => /andP[/KA -> /KA ->].
  move/(alt_count_le (P := A)) => h.
  have : 2 * l <= l.-1 + 1 + l.-1 by rewrite -cAB (leq_add (leq_trans h _) cB) // leq_add2r.
  by rewrite leqNgt addn1 prednK // mul2n -addnn ltn_add2l ltn_predL l0.
case/not_sorted_split => s1 [a [b [s2 [tE]]]] /=; rewrite negbK => /andP[Aa Ab].
move: ut bt cB cAB; rewrite {t st}tE => ut bt cB cAB.
have /andP[ab _] := (cat_sorted2 bt).2.
move: (ab); rewrite count_blueE /= Aa Ab /= => /andP[anb /andP[a2 b2]].
move: ut; rewrite cat_uniq => /and3P[_ /hasPn hs1 /= /andP[]].
rewrite inE negb_or => /andP[_ as2] /andP[bs2 _].
have nK1 x : x \in s1 -> ~~ (x < 2).
  move=> xs; apply/negP => x2; case/orP: (lt2_cases x2 a2 b2 anb) => /eqP xE.
    by move: (hs1 a); rewrite !inE eqxx -xE xs => /(_ isT).
  by move: (hs1 b); rewrite !inE eqxx orbT -xE xs => /(_ isT).
have nK2 x : x \in s2 -> ~~ (x < 2).
  move=> xs; apply/negP => x2; case/orP: (lt2_cases x2 a2 b2 anb) => /eqP xE.
    by move: as2; rewrite -xE xs.
  by move: bs2; rewrite -xE xs.
have tE : s1 ++ [:: a, b & s2] = rcons s1 a ++ b :: s2 by rewrite cat_rcons.
move: bt cB cAB; rewrite tE => /cat_sorted2[bt1 bt3] cB cAB.
have alt1 : sorted (alt_rel A) (rcons s1 a).
  apply: (sub_in_sorted _ (allss _) bt1).
  move=> u v uP vP uv; apply: (alt u v uv); apply/negP => /andP[u2 v2].
  have ea w : w \in rcons s1 a -> w < 2 -> w = a.
    by rewrite mem_rcons inE => /orP[/eqP //|/nK1 /negPf ->].
  by move: uv; rewrite (ea u uP u2) (ea v vP v2) sg_irrefl.
have alt3 : sorted (alt_rel A) (b :: s2).
  apply: (sub_in_sorted _ (allss _) bt3).
  move=> u v uP vP uv; apply: (alt u v uv); apply/negP => /andP[u2 v2].
  have eb w : w \in b :: s2 -> w < 2 -> w = b.
    by rewrite inE => /orP[/eqP //|/nK2 /negPf ->].
  by move: uv; rewrite (eb u uP u2) (eb v vP v2) sg_irrefl.
move: cB cAB; rewrite !count_cat => cB cAB.
have h1 := alt_count_le alt1; have h3 := alt_count_le alt3.
set y1 := count (predC A) (rcons s1 a) in cB cAB h1 *.
set y3 := count (predC A) (b :: s2) in cB cAB h3 *.
set x1 := count A (rcons s1 a) in cAB h1 *.
set x3 := count A (b :: s2) in cAB h3 *.
have yy : (y1.+1 + y3.+1) + (y1 + y3) = ((y1 + y3) + (y1 + y3)).+2 by rewrite !addSn !addnS.
have [e1 e3] : x1 = y1.+1 /\ x3 = y3.+1.
  apply: add_tight; try by rewrite -addn1.
  by rewrite -(leq_add2r (y1 + y3)) cAB yy e2l !ltnS leq_add.
have ey : y1 + y3 = l.-1.
  by move: cAB; rewrite e1 e3 yy e2l => -[]; rewrite !addnn => /double_inj.
have := alt_count_eq alt1 e1; rewrite map_rcons /alt_pattern cats1 => /rcons_inj[m1 _].
have := alt_count_eq alt3 e3; rewrite alt_patternE /= => -[_ m3].
have c1 : map count_cls s1 = map (pair false) (map A s1).
  by rewrite -map_comp; apply/eq_in_map => x /nK1 /negPf; rewrite /count_cls => ->.
have c3 : map count_cls s2 = map (pair false) (map A s2).
  by rewrite -map_comp; apply/eq_in_map => x /nK2 /negPf; rewrite /count_cls => ->.
exists y1; first by rewrite -ey leq_addr.
rewrite -tE map_cat /= c1 c3 m1 m3 /count_cls a2 b2 Aa Ab /blue_pattern -ey addKn.
by rewrite !map_flatten !map_nseq /y1 /y3 /= Ab.
Qed.

(** Blue paths: at most [2l (2l-2)!].  A blue path is determined by its pattern of classes
    (at most [l] of them), the order of [0] and [1], the sequence of its vertices in [B], and
    the sequence of its vertices in [A - {0, 1}] ([map_filter_inj]). *)
Lemma count_blue :
  #|injective_homs (path_graph (2 * l)) (compl (count_graph l))| <= 2 * l * (2 * l - 2)`!.
Proof.
rewrite card_injective_homs_path ?(leq_trans _ ll) //.
set Blue := [set t | _].
pose C c := preim count_cls (pred1 c).
pose U n c := [set u : n.-tuple V | all (C c) u & uniq u].
pose fil n c (t : seq V) : n.-tuple V := insubd [tuple of nseq n x0] (filter (C c) t).
pose pt (i : 'I_l) : (2 * l).-tuple (bool * bool) :=
  insubd [tuple of nseq (2 * l) (true, true)] (blue_pattern i).
pose enc (t : (2 * l).-tuple V) := (map_tuple count_cls t, fil 2 (true, true) t,
  fil l.-1 (false, true) t, fil l.-1 (false, false) t).
have filE n c (t : seq V) i : map count_cls t = blue_pattern i -> i <= l.-1 ->
    count (pred1 c) (blue_pattern i) = n -> val (fil n c t) = filter (C c) t.
  by move=> mt il ci; apply: insubdK; rewrite unfold_in size_filter -count_map mt ci.
have str (t : (2 * l).-tuple V) :
    t \in Blue -> exists2 i, i <= l.-1 & map count_cls t = blue_pattern i.
  by rewrite inE => /(blue_structure (size_tuple t)).
have f0 (u : seq V) j : map count_cls u = blue_pattern j -> j <= l.-1 ->
    filter (C (true, false)) u = [::].
  by move=> mu jl; apply/eqP; rewrite -size_eq0 size_filter -count_map mu count_blue_pattern.
have encI : {in Blue &, injective enc}.
  move=> t t' /str[i il mt] /str[i' il' mt']; rewrite /enc => -[mtt e1 e2 e3].
  apply: val_inj; apply: (map_filter_inj mtt) => -[[] []].
  - rewrite -(filE 2 (true, true) _ _ mt il (count_blue_pattern (true, true) il)) e1.
    exact: (filE 2 (true, true) _ _ mt' il' (count_blue_pattern (true, true) il')).
  - by rewrite (f0 _ _ mt il) (f0 _ _ mt' il').
  - rewrite -(filE _ (false, true) _ _ mt il (count_blue_pattern (false, true) il)) e2.
    exact: (filE _ (false, true) _ _ mt' il' (count_blue_pattern (false, true) il')).
  rewrite -(filE _ (false, false) _ _ mt il (count_blue_pattern (false, false) il)) e3.
  exact: (filE _ (false, false) _ _ mt' il' (count_blue_pattern (false, false) il')).
have encD : enc @: Blue \subset
    setX (setX (setX (pt @: setT) (U 2 (true, true))) (U l.-1 (false, true)))
      (U l.-1 (false, false)).
  apply/subsetP => _ /imsetP[t tB ->]; have [i il mt] := str t tB.
  have ut : uniq t by move: tB; rewrite inE seq_simple_pathE => /and3P[].
  have fU n c : count (pred1 c) (blue_pattern i) = n -> fil n c t \in U n c.
    by move=> ci; rewrite inE (filE _ _ _ _ mt il ci) filter_all filter_uniq.
  rewrite /enc !in_setX /= !fU ?(count_blue_pattern _ il) // !andbT.
  have il' : i < l by rewrite (leq_ltn_trans il) // ltn_predL.
  apply/imsetP; exists (Ordinal il'); rewrite ?inE //.
  by apply: val_inj; rewrite /= mt insubdK // unfold_in -mt size_map size_tuple.
rewrite -(card_in_imset encI); apply: leq_trans (subset_leq_card encD) _.
rewrite !cardsX !card_uniq_tuples.
have cC c a b : a <= b -> b <= 3 * l - 1 -> C c =i [pred x : V | a <= x < b] -> #|C c| = b - a.
  by move=> ab b3 e; rewrite (eq_card e) card_range.
have c11 : #|C (true, true)| = 2.
  rewrite (@cC _ 0 2) ?(leq_trans ll lV) // => x; rewrite !inE /count_cls xpair_eqE !eqb_id.
  by case: ltnP => //= x2; apply: leq_trans x2 ll.
have c01 : #|C (false, true)| = 2 * l - 2.
  by rewrite (@cC _ 2 (2 * l)) // => x; rewrite !inE /count_cls xpair_eqE eqbF_neg eqb_id -leqNgt.
have c00 : #|C (false, false)| = l.-1.
  rewrite -cardB; apply: eq_card => x.
  rewrite !inE /count_cls xpair_eqE !eqbF_neg -!leqNgt ltn_ord andbT.
  by apply/andb_idl => /(leq_trans ll).
have e2 : 2 * l - 2 = l.-1 + l.-1 by rewrite e2l subSS subSS subn0.
apply: leq_trans (leq_mul (leq_mul (leq_mul (leq_imset_card _ _) (leqnn _)) (leqnn _)) (leqnn _)) _.
rewrite cardsT card_ord c11 c01 c00 !ffactnn e2.
by rewrite -[(l.-1 + l.-1)`!](@ffact_fact _ l.-1) ?leq_addl // addnK mulnA (mulnC l).
Qed.

End Count.

(** Fewer than [(2l)!] labelled monochromatic paths on [2l] vertices. *)
Theorem count_bound (l : nat) : 2 <= l ->
  #|injective_homs (path_graph (2 * l)) (count_graph l)| +
  #|injective_homs (path_graph (2 * l)) (compl (count_graph l))| < (2 * l)`!.
Proof.
move=> l2; apply: leq_trans (count_red l2); rewrite ltn_add2l.
apply: leq_ltn_trans (count_blue l2) _.
have -> : 2 * l - 1 = (2 * l - 2).+1.
  by rewrite -subSn // mul2n -addnn (leq_add (ltnW l2) (ltnW l2)).
rewrite factS mulnA ltn_pmul2r ?fact_gt0 // ltn_pmul2l // ltnS.
by rewrite leq_subRL ?mul2n -?addnn ?leq_add2r // (leq_trans l2) ?leq_addl.
Qed.

(** A graph on [3l - 1] vertices with fewer than [(2l)!] labelled monochromatic paths on [2l]
    vertices. *)
Corollary count_graph_exists (l : nat) : 2 <= l ->
  exists2 G : sgraph, #|G| = 3 * l - 1 &
    #|injective_homs (path_graph (2 * l)) G| +
    #|injective_homs (path_graph (2 * l)) (compl G)| < (2 * l)`!.
Proof. by move=> l2; exists (count_graph l); [exact: card_ord|exact: count_bound]. Qed.
