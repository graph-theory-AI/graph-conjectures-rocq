(** * Graphs given by edge lists, and strategies checked by computation

Let [Gr] be the graph [edge_list_graph n es] on [0, ..., n-1].  Given a table [N] of the
neighbourhoods and a table [Dt] of the distances, computed in advance, boolean checks on natural
numbers, decided by computation, give the edges ([edgeE]), the distances ([distE]) and the
connectivity ([edge_list_connected]) of [Gr], and two strategies:
- for the survivor against any number of zombies, running along a cycle of [Gr]
  ([ring_escape1], [ring_escape2], by the escape lemma of game.v);
- for two zombies, each one going to the first neighbour closer to the survivor: the positions
  reachable in [t] rounds are listed by [win], and the zombies win if they capture in each of
  them ([win_zombies_win]). *)

From GraphTheory Require Import digraph sgraph.
From GC.GraphLib Require Import misc(ord_all, ord_all2).
From GC.misc.AX_zombie_number_leaf_attachment_invariance Require main.
From GC.misc.AX_zombie_number_leaf_attachment_invariance Require Import distance game.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation edge_list_graph := GC.GraphLib.misc.edge_list_graph.
Abbreviation graph_dist := main.graph_dist.
Abbreviation cop_position := main.cop_position.
Abbreviation captured := main.captured.
Abbreviation zombies_capture := main.zombies_capture.
Abbreviation zombies_win := main.zombies_win.

(** The neighbours of [v] in [edge_list_graph n es]. *)
Definition nbrs_spec n (es : seq (nat * nat)) (v : nat) : seq nat :=
  [seq w <- iota 0 n | (v != w) && (((v, w) \in es) || ((w, v) \in es))].

(** The distances, by [n] rounds of relaxation from the neighbourhood table [N] (only used to
    compute the table, which is then checked by [dist_ok]). *)
Definition dist_table n (N : seq (seq nat)) : seq (seq nat) :=
  let relax d :=
    [seq foldl minn (nth 0 d v) [seq (nth 0 d w).+1 | w <- nth [::] N v] | v <- iota 0 n] in
  [seq iter n relax [seq if v == x then 0 else n | v <- iota 0 n] | x <- iota 0 n].

Section Tables.
Variables (n : nat) (es : seq (nat * nat)) (N Dt : seq (seq nat)).
Local Abbreviation Gr := (edge_list_graph n es).

Definition nbrs (v : nat) : seq nat := nth [::] N v.
Definition D (x y : nat) : nat := nth 0 (nth [::] Dt x) y.

(** The first neighbour of [x] closer to [s]. *)
Definition mvn (x s : nat) : nat := head x [seq y <- nbrs x | D y s < D x s].

(** The conditions of [graph_distE] on [D x], and some neighbour of [y != x] is closer to
    [x]. *)
Definition dist_ok1 (x y : nat) : bool :=
  [&& D x x == 0, D x y < n, all (fun z => D x y <= (D x z).+1) (nbrs y),
      (y == x) || has (fun z => (D x z).+1 == D x y) (nbrs y)
    & (y == x) || has (fun z => D z x < D y x) (nbrs y)].

Definition dist_ok : bool := all (fun x => all (dist_ok1 x) (iota 0 n)) (iota 0 n).

Hypothesis N_ok : N == [seq nbrs_spec n es v | v <- iota 0 n].
Hypothesis Dt_ok : dist_ok.

Lemma nbrsE v w : v < n ->
  (w \in nbrs v) = [&& w < n, v != w & ((v, w) \in es) || ((w, v) \in es)].
Proof.
move=> vn; rewrite /nbrs (eqP N_ok) (nth_map 0) ?size_iota // nth_iota // mem_filter.
by rewrite mem_iota andbC.
Qed.

Lemma nbrs_lt v w : v < n -> w \in nbrs v -> w < n.
Proof. by move=> vn; rewrite nbrsE // => /andP[]. Qed.

Lemma edgeE (x y : Gr) : x -- y = (val y \in nbrs (val x)).
Proof. by rewrite nbrsE // ltn_ord. Qed.

Lemma dist_okP (x y : Gr) : dist_ok1 (val x) (val y).
Proof. exact: ord_all2 Dt_ok. Qed.

Lemma distE (x y : Gr) : graph_dist x y = D (val x) (val y).
Proof.
apply: (graph_distE (d := fun u : Gr => D (val x) (val u))) => [|u v | u ux | u].
- by case/and5P: (dist_okP x x) => /eqP.
- by rewrite edgeE; case/and5P: (dist_okP x u) => _ _ /allP h _ _ /h.
- case/and5P: (dist_okP x u) => _ _ _ /orP[/eqP/val_inj ux' | /hasP[v vu /eqP dv]] _.
    by rewrite ux' eqxx in ux.
  have vn := nbrs_lt (ltn_ord u) vu.
  by exists (Ordinal vn); rewrite // sg_sym edgeE.
- by case/and5P: (dist_okP x u); rewrite card_ord.
Qed.

Lemma edge_list_connected : connected [set: Gr].
Proof.
apply: connectedTI => x y; apply: connect_graph_dist.
by rewrite distE card_ord; case/and5P: (dist_okP x y).
Qed.

Lemma mvn_lt x s : x < n -> mvn x s < n.
Proof.
rewrite /mvn; case E: [seq _ <- _ | _] => [//|a l] xn /=.
by have := mem_head a l; rewrite -E mem_filter => /andP[_ /(nbrs_lt xn)].
Qed.

(** The zombie move to the first neighbour closer to the survivor. *)
Definition mv (x s : Gr) : Gr := insubd x (mvn (val x) (val s)).

Lemma mvE x s : val (mv x s) = mvn (val x) (val s).
Proof. by rewrite val_insubd mvn_lt ?ltn_ord. Qed.

Lemma mvP (x s : Gr) : x != s -> x -- mv x s /\ graph_dist (mv x s) s < graph_dist x s.
Proof.
move=> xs; case/and5P: (dist_okP s x) => _ _ _ _ /orP[/eqP/val_inj sx | ne].
  by rewrite sx eqxx in xs.
have : mvn (val x) (val s) \in [seq y <- nbrs (val x) | D y (val s) < D (val x) (val s)].
  by move: ne; rewrite has_filter /mvn; case: [seq _ <- _ | _] => // a l; rewrite mem_head.
by rewrite mem_filter edgeE !distE mvE => /andP[].
Qed.

(** ** The survivor runs along a cycle

The survivor at [s] runs along a cycle [r = [:: r_0; ...; r_(l-1)]] of the graph, in the order
of [r] ([nxn r s] is the next vertex).  A zombie at [x] is given the position [index x r] if [x]
is on [r], and the position [- D x r_0] otherwise; [gap r x s] is the number of steps from this
position to the survivor, in the order of [r] and modulo [l].  [okn r x s] says that the
survivor is on [r] and that the gap is between [2] and [(l - 1) / 2].  [ring_ok r] checks the
hypotheses of the escape lemma. *)

Definition gap (r : seq nat) (x s : nat) : nat :=
  if x \in r then (index s r + size r - index x r) %% size r
  else (index s r + D x (head 0 r)) %% size r.

Definition okn (r : seq nat) (x s : nat) : bool :=
  [&& s \in r, 2 <= gap r x s & gap r x s <= (size r).-1./2].

Definition nxn (r : seq nat) (s : nat) : nat :=
  if s \in r then nth 0 r ((index s r).+1 %% size r) else s.

Definition ring_ok (r : seq nat) : bool :=
  all (fun s => (nxn r s < n) && ((nxn r s == s) || (nxn r s \in nbrs s))) (iota 0 n) &&
  all (fun x => all (fun s => okn r x s ==> (x != s) && all (fun y =>
      (D y s < D x s) ==> (y != s) && okn r y (nxn r s)) (nbrs x)) (iota 0 n)) (iota 0 n).

Lemma ring_escape (opts : seq (seq nat)) k : all ring_ok opts ->
  (forall Z0 : cop_position Gr k, exists (c : 'I_(size opts)) (s0 : Gr),
     forall i, okn (nth [::] opts c) (val (Z0 i)) (val s0)) ->
  ~ zombies_win Gr k.
Proof.
move=> /allP rok; pose r (c : 'I_(size opts)) := nth [::] opts c.
have rokc c : ring_ok (r c) by apply/rok/mem_nth.
apply: (escape_win (ok := fun c (x s : Gr) => okn (r c) (val x) (val s))
                   (nx := fun c (s : Gr) => insubd s (nxn (r c) (val s)))).
- by move=> c x s; case/andP: (rokc c) => _ /(ord_all2 x s)/implyP h /h/andP[].
- move=> c s; case/andP: (rokc c) => /(ord_all s)/andP[lt dom] _.
  by rewrite /dominates -val_eqE edgeE val_insubd lt eq_sym.
- move=> c x s y oks; rewrite edgeE !distE.
  case/andP: (rokc c) => _ /(ord_all2 x s)/implyP/(_ oks)/andP[_ /allP h] /h/implyP hy /hy.
  case/andP: (rokc c) => /(ord_all s)/andP[lt _] _.
  by rewrite val_insubd lt.
Qed.

(** The table of the survivor starts [s] satisfying [okn r x s], for each strategy [r] and each
    zombie start [x]; every zombie start, and every pair of zombie starts, admits a common good
    start of some strategy ([covered1], [covered2]). *)
Definition good (opts : seq (seq nat)) : seq (seq (seq nat)) :=
  [seq [seq [seq s <- iota 0 n | okn r x s] | x <- iota 0 n] | r <- opts].

Definition covered1 (T : seq (seq (seq nat))) : bool :=
  all (fun x => has (fun gr => has predT (nth [::] gr x)) T) (iota 0 n).

Definition covered2 (T : seq (seq (seq nat))) : bool :=
  all (fun x1 => all (fun x2 =>
    has (fun gr => has (fun s => s \in nth [::] gr x2) (nth [::] gr x1)) T) (iota 0 n)) (iota 0 n).

Lemma goodP opts c x s : c < size opts -> x < n ->
  (s \in nth [::] (nth [::] (good opts) c) x) = okn (nth [::] opts c) x s && (s < n).
Proof.
move=> co xn; rewrite (nth_map [::]) // (nth_map 0) ?size_iota // nth_iota //.
by rewrite mem_filter mem_iota.
Qed.

Lemma ord2_all (P : 'I_2 -> Prop) : P ord0 -> P ord_max -> forall i, P i.
Proof. by move=> P0 P1 [[|[|//]] lt]; [move: P0 | move: P1]; congr P; apply: val_inj. Qed.

Lemma ring_escape1 opts : all ring_ok opts -> covered1 (good opts) -> ~ zombies_win Gr 1.
Proof.
move=> rok cov; apply: ring_escape rok _ => Z0.
have /(has_nthP [::])[c] := ord_all (Z0 ord0) cov; rewrite size_map => co.
case/hasP=> s; rewrite goodP ?ltn_ord // => /andP[ok sn] _.
by exists (Ordinal co), (Ordinal sn) => i; rewrite (ord1 i).
Qed.

Lemma ring_escape2 opts : all ring_ok opts -> covered2 (good opts) -> ~ zombies_win Gr 2.
Proof.
move=> rok cov; apply: ring_escape rok _ => Z0.
have /(has_nthP [::])[c] := ord_all2 (Z0 ord0) (Z0 ord_max) cov; rewrite size_map => co.
case/hasP=> s; rewrite !goodP ?ltn_ord // => /andP[ok1 sn] /andP[ok2 _].
by exists (Ordinal co), (Ordinal sn); apply: ord2_all.
Qed.

(** ** Two zombies

Positions are triples [(z1, z2, s)] of natural numbers. *)

Definition capt (p : nat * nat * nat) : bool := (p.1.1 == p.2) || (p.1.2 == p.2).

Definition zmove (p : nat * nat * nat) : nat * nat * nat := (mvn p.1.1 p.2, mvn p.1.2 p.2, p.2).

Definition smoves (p : nat * nat * nat) : seq (nat * nat * nat) :=
  [seq (p.1, s') | s' <- p.2 :: nbrs p.2].

(** The zombies, playing [mvn], capture within [t] rounds from every position of [L]. *)
Fixpoint win (t : nat) (L : seq (nat * nat * nat)) : bool :=
  if t is t'.+1 then
    win t' (undup (flatten [seq smoves (zmove p) | p <- L & ~~ capt p && ~~ capt (zmove p)]))
  else all capt L.

(** The position, when the zombies are at [Z] and the survivor at [s]. *)
Definition pos (Z : cop_position Gr 2) (s : Gr) : nat * nat * nat :=
  (val (Z ord0), val (Z ord_max), val s).

Lemma captured2 (Z : cop_position Gr 2) (s : Gr) : captured Z s = capt (pos Z s).
Proof.
rewrite /capt /= !val_eqE; apply/existsP/orP => [[] | [] zs]; [|by exists ord0 | by exists ord_max].
by apply: ord2_all => ->; [left | right].
Qed.

Lemma win_capture t L (Z : cop_position Gr 2) (s : Gr) :
  win t L -> pos Z s \in L -> zombies_capture t Z s.
Proof.
elim: t L Z s => [|t IH] L Z s /= w pL; rewrite captured2.
  by rewrite (allP w _ pL).
case: (boolP (capt _)) => //= cp.
have Zs i : Z i != s by move: cp; rewrite -captured2 => /existsPn.
pose Z' := [ffun i => mv (Z i) s].
have posZ' : pos Z' s = zmove (pos Z s) by rewrite /pos !ffunE !mvE.
apply/existsP; exists Z'; apply/andP; split.
  by apply/forallP => i; rewrite ffunE; have [-> ->] := mvP (Zs i).
rewrite captured2 posZ'; case: (boolP (capt _)) => //= cz.
apply/forallP => s'; apply/implyP => ss'; apply: IH w _.
rewrite mem_undup; apply/flatten_mapP; exists (pos Z s); first by rewrite mem_filter cp cz.
rewrite -[pos _ s']/((pos Z' s).1, val s') posZ'; apply: map_f.
by rewrite inE -edgeE val_eqE eq_sym.
Qed.

Lemma win_zombies_win t (a b : Gr) :
  win t [seq (val a, val b, s) | s <- iota 0 n] -> zombies_win Gr 2.
Proof.
move=> w; exists t; apply/existsP; exists [ffun i : 'I_2 => if i == ord0 then a else b].
apply/forallP => s; apply: win_capture w _; rewrite /pos !ffunE /=.
by apply: map_f; rewrite mem_iota ltn_ord.
Qed.

End Tables.
