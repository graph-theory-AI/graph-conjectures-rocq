(** * Gerencser-Gyarfas theorem: the blue path

The combinatorial core of the Gerencser-Gyarfas theorem (see gerencser_gyarfas.v), stated in one
graph [H] (the blue graph, the complement of the red graph).  We are given two vertices [u0] and
[ue], a sequence [mid] of further vertices, and a set of "good" vertices; every good vertex [z]
is adjacent to [u0] and [ue], and to one of any two consecutive vertices of [mid]
([sorted (pairrel z) mid]).  Then, from [t] good vertices outside [u0 :: ue :: mid], with
[m = b + 2t <= size mid + 3] ([b] is [0] or [1]), one builds a path on [m] vertices
([blue_path]).

The greedy construction ([greedy]) follows the Lean formalization by FormalCommons
(https://github.com/FormalCommons/ramsey/blob/4b08838aff60aefe5c56aa0139e87e60691d1dd9/Ramsey/GraphRamsey/PathRamseyUpper.lean,
mathematics only).  It keeps two disjoint paths [p1] and [p2] whose four ends are good, and uses
the vertices of [mid] by pairs.  For the next good vertex [x] and the next pair, one vertex [w] of
the pair is adjacent to two of [x], [a = last p1] and [c = head p2]: either [w, x] is appended to
[p1] after [a], or [x, w] is put before [p2], or [p1 ++ w :: p2] becomes the first path and [[x]]
the second one.  Finally [u0 :: p1 ++ ue :: p2] is a path on [2t] vertices, and if [b = 1], a
spare pair at the front of [mid] gives one more vertex. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From mathcomp Require Import boot.
From GC.GraphLib Require Import misc(seq_simple_path).
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require Import paths.
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require Import
  count_seq(not_sorted_split).

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Sequences *)

Section Seq.
Variable T : eqType.
Implicit Types (s : seq T) (x y : T).

(** A sequence that is not sorted for [e] has two consecutive entries not related by [e]. *)
Lemma perm_pool S xs mid x y1 y2 :
  perm_eq (S ++ x :: xs ++ y1 :: y2 :: mid) (x :: y1 :: y2 :: S ++ xs ++ mid).
Proof.
rewrite -cat1s perm_catCA /= perm_cons catA -[y1 :: y2 :: mid]/([:: y1; y2] ++ mid).
by rewrite perm_catCA -catA.
Qed.

(** The vertices of the two paths after the three operations of the greedy step. *)
Lemma perm_op1 p1 p2 x w : perm_eq ((p1 ++ [:: w; x]) ++ p2) (w :: x :: p1 ++ p2).
Proof. by rewrite -catA (perm_catCA p1 [:: w; x] p2). Qed.

Lemma perm_op2 p1 p2 x w : perm_eq (p1 ++ x :: w :: p2) (w :: x :: p1 ++ p2).
Proof.
rewrite -[x :: w :: p2]/([:: x; w] ++ p2) (perm_catCA p1 [:: x; w] p2).
exact: permEl (perm_catCA [:: x] [:: w] _).
Qed.

Lemma perm_op3 p1 p2 x w : perm_eq ((p1 ++ w :: p2) ++ [:: x]) (w :: x :: p1 ++ p2).
Proof.
rewrite -catA (perm_catCA p1 [:: w] (p2 ++ [:: x])) perm_cons.
by rewrite catA (perm_catC _ [:: x]).
Qed.

(** The vertices of a pool [S ++ x :: xs ++ y1 :: y2 :: mid] after the use of [x] and of a
    vertex [w] of the pair [y1, y2]. *)
Lemma uniq_pick S xs mid x y1 y2 w : w \in [:: y1; y2] ->
  uniq (S ++ x :: xs ++ y1 :: y2 :: mid) ->
  uniq (w :: x :: S ++ xs ++ mid) /\
  {subset w :: x :: S ++ xs ++ mid <= S ++ x :: xs ++ y1 :: y2 :: mid}.
Proof.
have P := perm_pool S xs mid x y1 y2.
rewrite (perm_uniq P) !inE => hw u; split=> [|z].
  move: u; rewrite /= !inE !negb_or; case/orP: hw => /eqP-> /and4P[/and3P[a b c] /andP[_ d] e ->];
  by rewrite eq_sym ?a ?b ?c ?d ?e.
by rewrite (perm_mem P) !inE; case/orP: hw => /eqP-> /or3P[]->; rewrite ?orbT.
Qed.

End Seq.

(** ** Simple paths *)

Section SimplePaths.
Variable G : sgraph.
Implicit Types (s : seq G) (x y z : G).

Lemma seq_simple_path_rcons s x :
  seq_simple_path s -> x \notin s -> last x s -- x -> seq_simple_path (rcons s x).
Proof.
case: s => [|a s] // ps xs ax; move: ps.
by rewrite !seq_simple_pathE size_rcons rcons_uniq xs /= rcons_path ax => /andP[-> ->].
Qed.

(** A vertex adjacent to two consecutive vertices of a simple path can be inserted between
    them. *)
Lemma seq_simple_path_insert s1 s2 x y z :
  seq_simple_path (s1 ++ y :: z :: s2) -> x \notin s1 ++ y :: z :: s2 -> y -- x -> x -- z ->
  seq_simple_path (s1 ++ y :: x :: z :: s2).
Proof.
rewrite !seq_simple_pathE !size_cat /= => /and3P[_ u]; rewrite !sorted_cat_cons /=.
case/andP=> -> /andP[_ ->] xs -> -> /=; rewrite andbT -cat_rcons -cat1s uniq_catCA /=.
by rewrite cat_rcons xs u addnS.
Qed.

End SimplePaths.

(** ** The greedy construction *)

Section Greedy.
Variables (H : sgraph) (good : pred H).
Implicit Types (p s mid xs : seq H) (x y z w : H).

(** [z] is adjacent to one of [y] and [y']. *)
Definition pairrel z : rel H := fun y y' => (z -- y) || (z -- y').

(** A path whose two ends are good. *)
Definition gpath p := if p is a :: q then [&& path (--) a q, good a & good (last a q)] else false.

(** One vertex of a pair is adjacent to two of any three good vertices. *)
Lemma two_of_three a c x y1 y2 : (forall z, good z -> pairrel z y1 y2) ->
  good a -> good c -> good x -> exists2 w, w \in [:: y1; y2] &
  [|| (a -- w) && (x -- w), (c -- w) && (x -- w) | (a -- w) && (c -- w)].
Proof.
move=> h /h/orP[] ha /h/orP[] hc /h/orP[] hx;
  first [by exists y1; rewrite ?inE ?eqxx ?ha ?hc ?hx ?orbT
        |by exists y2; rewrite ?inE ?eqxx ?ha ?hc ?hx ?orbT].
Qed.

(** One step of the construction: [x] and a vertex [w] of the pair are added. *)
Lemma greedy_step p1 p2 x y1 y2 : (forall z, good z -> pairrel z y1 y2) ->
  gpath p1 -> gpath p2 -> good x ->
  exists p1' p2' w, [/\ w \in [:: y1; y2], gpath p1', gpath p2' &
    perm_eq (p1' ++ p2') (w :: x :: p1 ++ p2)].
Proof.
case: p1 p2 => [|a1 q1] [|a2 q2] // hp /and3P[pq1 ga1 ga] /and3P[pq2 ga2 gc] gx.
have [w hw /or3P[/andP[aw xw]|/andP[cw xw]|/andP[aw cw]]] := two_of_three hp ga ga2 gx.
- exists (a1 :: q1 ++ [:: w; x]), (a2 :: q2), w.
  split=> //; last exact: (perm_op1 (a1 :: q1) (a2 :: q2) x w).
    by rewrite /= cat_path last_cat /= pq1 aw sg_sym xw ga1 gx.
  by rewrite /= pq2 ga2.
- exists (a1 :: q1), [:: x, w, a2 & q2], w.
  split=> //; last exact: (perm_op2 (a1 :: q1) (a2 :: q2) x w).
    by rewrite /= pq1 ga1.
  by rewrite /= xw sg_sym cw pq2 gx gc.
- exists (a1 :: q1 ++ w :: a2 :: q2), [:: x], w.
  split=> //; last exact: (perm_op3 (a1 :: q1) (a2 :: q2) x w).
    by rewrite /= cat_path last_cat /= pq1 aw sg_sym cw pq2 ga1.
  by rewrite /= gx.
Qed.

(** The greedy construction: [xs] are further good vertices, with two vertices of [mid] for each
    of them. *)
Lemma greedy xs mid p1 p2 :
  (forall z, good z -> sorted (pairrel z) mid) -> all good xs -> 2 * size xs <= size mid ->
  uniq (p1 ++ p2 ++ xs ++ mid) -> gpath p1 -> gpath p2 ->
  exists d1 d2, [/\ gpath d1, gpath d2, uniq (d1 ++ d2),
    {subset d1 ++ d2 <= p1 ++ p2 ++ xs ++ mid} & size (d1 ++ d2) = size (p1 ++ p2) + 2 * size xs].
Proof.
elim: xs mid p1 p2 => [|x xs IH] mid p1 p2 hm.
  move=> _ _ u g1 g2; exists p1, p2; split=> //; last by rewrite muln0 addn0.
    by move: u; rewrite catA cat_uniq => /andP[].
  by move=> z zp; rewrite /= catA mem_cat zp.
case: mid hm => [|y1 [|y2 mid]] hm //= /andP[gx gxs];
  rewrite mulnS !ltnS ?ltn0 // => hs u g1 g2.
have hpair z : good z -> pairrel z y1 y2 by move/hm => /andP[].
have hmid z : good z -> sorted (pairrel z) mid by move/hm => /andP[_ /path_sorted].
have [p1' [p2' [w [hw g1' g2' P]]]] := greedy_step hpair g1 g2 gx.
move: u; rewrite catA => /(uniq_pick hw) [u' sub].
have P' : perm_eq (p1' ++ p2' ++ xs ++ mid) (w :: x :: (p1 ++ p2) ++ xs ++ mid).
  by rewrite catA; apply: perm_cat P (perm_refl (xs ++ mid)).
have [|d1 [d2 [h1 h2 hu hsub hsize]]] := IH mid p1' p2' hmid gxs hs _ g1' g2'.
  by rewrite (perm_uniq P').
exists d1, d2; split=> // [z /hsub|]; first by rewrite (perm_mem P'); apply: sub.
by rewrite hsize (perm_size P) /= !addnS addSn.
Qed.

(** ** The blue path *)

Variables u0 ue : H.
Hypothesis good_ends : forall z, good z -> (u0 -- z) && (z -- ue).

(** A path on [2t] vertices whose last vertex is good. *)
Lemma even_path X mid : 2 <= size X -> all good X ->
  (forall z, good z -> sorted (pairrel z) mid) -> 2 * (size X - 2) <= size mid ->
  uniq (u0 :: ue :: X ++ mid) ->
  exists2 L, seq_simple_path L &
    [/\ size L = 2 * size X, good (last u0 L) & {subset L <= u0 :: ue :: X ++ mid}].
Proof.
case: X => [|x1 [|x2 xs]] // _ /and3P[g1 g2 gxs] hm hs.
have {}hs : 2 * size xs <= size mid by move: hs; rewrite /= !subSS subn0.
rewrite cons_uniq [uniq (ue :: _)]cons_uniq inE negb_or => /and3P[/andP[u0e u0X] ueX u].
have [] := greedy hm gxs hs (p1 := [:: x1]) (p2 := [:: x2]) u; rewrite /= ?g1 ?g2 //.
case=> [|a1 q1] [[|a2 q2] [// g1' g2' hu hsub hsize]] //.
case/and3P: g1' => pq1 ga1 gl1; case/and3P: g2' => pq2 ga2 gl2.
pose L := u0 :: (a1 :: q1) ++ ue :: a2 :: q2.
have P : perm_eq L [:: u0, ue & (a1 :: q1) ++ a2 :: q2].
  by rewrite /L perm_cons (perm_catCA (a1 :: q1) [:: ue] (a2 :: q2)).
have nX z : z \notin [:: x1, x2 & xs] ++ mid -> z \notin (a1 :: q1) ++ a2 :: q2.
  by apply: contra => /hsub.
exists L; last split.
- rewrite seq_simple_pathE (perm_uniq P) cons_uniq [uniq (ue :: _)]cons_uniq inE negb_or.
  rewrite u0e hu (nX u0 u0X) (nX ue ueX) /L /= cat_path /= pq1 pq2.
  have /andP[-> _] := good_ends ga1; have /andP[_ ->] := good_ends gl1.
  by rewrite sg_sym; have /andP[_ ->] := good_ends ga2.
- by move: hsize; rewrite (perm_size P) /= => ->; rewrite !mulnS.
- by rewrite /L /= last_cat.
- move=> z; rewrite (perm_mem P) => /predU1P[->|/predU1P[->|/hsub zX]].
  + exact: mem_head.
  + by rewrite !inE eqxx orbT.
  + by rewrite 2!in_cons zX !orbT.
Qed.

(** The blue path on [b + 2t] vertices, where [t = size X]. *)
Lemma blue_path X mid (b : bool) : 0 < size X -> all good X ->
  (forall z, good z -> sorted (pairrel z) mid) -> b + (size X).*2 <= size mid + 3 ->
  uniq (u0 :: ue :: X ++ mid) ->
  exists2 L : seq H, seq_simple_path L & b + (size X).*2 <= size L.
Proof.
move=> X0 gX hm hs u.
case: (ltngtP (size X) 1) X0 => [//|X2 _|X1 _]; last first.
  case: X X1 gX u {hs} => [|x [|//]] // _ /andP[gx _].
  rewrite cons_uniq [uniq (ue :: _)]cons_uniq !inE !negb_or.
  case/and3P=> /and3P[u0e u0x _] /andP[uex _] _; exists [:: u0; x; ue]; last by case: b.
  rewrite /= !inE; have /andP[-> ->] := good_ends gx.
  by rewrite negb_or u0x u0e /= eq_sym uex.
have {}X2 : 2 <= size X by [].
case: b hs => hs; last first.
  have [|L pL [sL _ _]] := even_path X2 gX hm _ u; last by exists L; rewrite // sL mul2n.
  rewrite mulnBr leq_subLR mul2n addnC; apply: leq_trans hs _; by rewrite leq_add2l.
(* [b] is true: the first two vertices of [mid] are kept for the last vertex. *)
have X4 : 4 <= (size X).*2 by rewrite (leq_double 2).
case: mid hm hs u => [|y1 [|y2 mid]] hm hs u; rewrite /= ?addn3 ?ltnS in hs.
1,2: by have := leq_trans X4 hs.
have hm' z : good z -> sorted (pairrel z) mid by move/hm => /andP[_ /path_sorted].
have : uniq ([:: y1; y2] ++ [:: u0, ue & X] ++ mid) by rewrite -uniq_catCA.
rewrite cons_uniq [uniq (y2 :: _)]cons_uniq inE negb_or => /and3P[/andP[_ n1] n2 uS].
have [|L pL [sL gL subL]] := even_path X2 gX hm' _ uS.
  by rewrite mulnBr leq_subLR mul2n addnC addn4.
have /hm/andP[pz _] := gL.
have [w hw zw] : exists2 w, w \in [:: y1; y2] & last u0 L -- w.
  by case/orP: pz => zw; [exists y1 | exists y2]; rewrite ?inE ?eqxx ?orbT.
exists (rcons L w); last by rewrite size_rcons sL mul2n.
apply: seq_simple_path_rcons => //.
  apply: contra (subL w) _; move: hw; rewrite !inE => /orP[]/eqP->; [exact: n1 | exact: n2].
by case: L pL {sL gL subL pz} zw => [|a L'].
Qed.

End Greedy.
