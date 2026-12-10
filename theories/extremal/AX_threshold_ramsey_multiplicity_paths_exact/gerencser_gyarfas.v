(** * The Gerencser-Gyarfas theorem: Ramsey numbers of paths, upper bound

For [2 <= m <= n], every graph on at least [n + m/2 - 1] vertices contains the path on [n]
vertices, or its complement contains the path on [m] vertices (L. Gerencser, A. Gyarfas, On
Ramsey-type problems, Ann. Univ. Sci. Budapest. Eotvos Sect. Math. 10 (1967), 167-170).  With
[n = m = 2l], every 2-colouring of the edges of [K_(3l-1)] has a monochromatic path on [2l]
vertices ([path_ramsey_upper]).

Proof (following the outline in the header of the Lean formalization
https://github.com/FormalCommons/ramsey/blob/4b08838aff60aefe5c56aa0139e87e60691d1dd9/Ramsey/GraphRamsey/PathRamseyUpper.lean,
mathematics only).  Call the edges of [G] red and those of its complement blue.  Induction on [n].
The induction gives a red path [u_0, ..., u_(n-2)] on [n - 1] vertices: for [m < n] from the case
[(n - 1, m)], and for [m = n] from the case [(n - 1, n - 1)], after exchanging [G] and its
complement if that gives a blue path.  Assume that there is no red path on [n] vertices, and let [X]
be a set of [t = m/2] other vertices.  Every [x] in [X] is blue to [u_0] and [u_(n-2)] (otherwise it
extends the red path), and blue to [u_j] or [u_(j+1)] for every [j] (otherwise it can be inserted
between them).  Group the interior vertices [u_1, ..., u_(n-3)] into disjoint consecutive pairs.
For a pair and any three vertices of [X], one vertex of the pair is blue to two of the three.  Using
one pair for each vertex of [X] after the first two, build greedily two disjoint blue paths that
alternate between [X] and the pairs, start and end in [X], and together cover [X]: each step adds a
vertex [x] of [X] and a vertex [w] of the next pair that is blue to two of [x] and the last vertices
[a], [c] of the two paths; it appends [w, x] to one path, or, if [w] is blue to [a] and [c], joins
the two paths through [w] and starts a new path at [x].  The two paths and [u_0], [u_(n-2)] form a
blue path on [2t] vertices.  If [m] is odd, a spare pair has a vertex blue to the last vertex of
this path, which gives [2t + 1 = m] vertices.

Paths are simple paths given as sequences ([seq_simple_path]).  The blue paths are built in
gg_blue.v; this file proves the inductive step ([gg_step]) and the induction ([gg_paths]). *)

From GraphTheory Require Import preliminaries digraph sgraph.
From mathcomp Require Import boot.
From GC.GraphLib Require Import misc(seq_simple_path, seq_simple_pathE,
  seq_simple_path_cons, seq_simple_path_take, seq_simple_path_rcons, seq_simple_path_insert,
  not_sorted_split).
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require main.
From GC.extremal.AX_threshold_ramsey_multiplicity_paths_exact Require Import paths gg_blue.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** A simple path of [H] on at least [k] vertices. *)
Definition has_path (H : sgraph) (k : nat) := exists2 s : seq H, seq_simple_path s & k <= size s.

Lemma has_path_compl2 (G : sgraph) k : has_path (compl (compl G)) k -> has_path G k.
Proof.
case=> s ps sk; exists s => //; move: ps; rewrite !seq_simple_pathE => /and3P[-> -> /=].
by apply: sub_sorted => x y /andP[xy]; rewrite /edge_rel /= xy negbK.
Qed.

Section Step.
Variable G : sgraph.

Lemma complE (x y : G) : (x : compl G) -- y = (x != y) && ~~ (x -- y).
Proof. by []. Qed.

(** The inductive step: a red path [u = u0 :: rcons mid ue] on [k >= 2] vertices, with at least
    [m/2] other vertices, gives a red path on [k + 1] vertices or a blue path on [m <= k + 1]
    vertices.  The vertices that do not give a longer red path are the good vertices of the blue
    graph (gg_blue.v). *)
Lemma gg_step (u : seq G) m : seq_simple_path u -> 2 <= size u -> 2 <= m <= (size u).+1 ->
  size u + m./2 <= #|G| -> has_path G (size u).+1 \/ has_path (compl G) m.
Proof.
case: u => [|u0 s] // pu; case/lastP: s pu => [|mid ue] // pu _ /andP[m2 ms] hG.
set u := u0 :: rcons mid ue in pu ms hG *.
have uu : uniq u by move: pu; rewrite seq_simple_pathE => /and3P[].
have ueu : ue \in u by rewrite /u inE mem_rcons mem_head orbT.
(* The vertices that cannot be added to the red path [u]. *)
pose good x := [&& x \notin u, ~~ u0 -- x, ~~ x -- ue &
                   sorted (fun y z => ~~ x -- y || ~~ x -- z) mid].
case: (pickP [pred x | (x \notin u) && ~~ good x]) => [x /andP[xu]|allg].
  move=> ngx; left; move: ngx; rewrite /good xu andTb !negb_and !negbK => /or3P[].
  - by move=> ux; exists (x :: u) => //; rewrite seq_simple_path_cons sg_sym ux xu.
  - move=> xue; exists (rcons u x); last by rewrite size_rcons.
    by apply: seq_simple_path_rcons; rewrite //= last_rcons sg_sym.
  case/not_sorted_split=> [s1 [y [z [s2 [mE]]]]]; rewrite negb_or !negbK => /andP[xy xz].
  have uE : u = (u0 :: s1) ++ y :: z :: rcons s2 ue by rewrite /u mE rcons_cat.
  exists ((u0 :: s1) ++ y :: x :: z :: rcons s2 ue).
    by apply: seq_simple_path_insert; rewrite -?uE // sg_sym.
  by rewrite uE !size_cat /= !addnS.
(* Otherwise [m/2] vertices off [u] give the blue path. *)
right; pose X := take m./2 (enum [predC u]).
have sX : size X = m./2.
  rewrite size_takel // -cardE -(leq_add2l (size u)).
  by rewrite -{2}(card_uniqP uu) cardC.
have gX x : x \in X -> good x.
  by move/mem_take; rewrite mem_enum inE => xu; move: (allg x); rewrite /= xu => /negbFE.
have ge (z : compl G) : good z -> ((u0 : compl G) -- z) && ((z : compl G) -- ue).
  case/and4P=> zu h1 h2 _; rewrite !complE h1 h2 !andbT; apply/andP; split.
    by apply: contraNneq zu => <-; apply: mem_head.
  by apply: contraNneq zu => ->.
have hm (z : compl G) : good z -> sorted (pairrel z) mid.
  case/and4P=> zu _ _; apply: (sub_in_sorted (P := mem u)); last first.
    by apply/allP => y ym; apply: (_ : y \in u); rewrite /u inE mem_rcons inE ym !orbT.
  have nz w : w \in u -> z != w by move=> wu; apply: contraNneq zu => ->.
  by move=> y y' yu y'u; rewrite /pairrel !complE !nz.
have uX : uniq [:: u0, ue & X ++ mid].
  have : uniq (u ++ X).
    rewrite cat_uniq uu take_uniq ?enum_uniq // andbT.
    by apply/hasPn => x /mem_take; rewrite mem_enum inE.
  have P : perm_eq (u ++ X) [:: u0, ue & X ++ mid].
    by rewrite /u /= cat_rcons perm_cons (perm_catCA mid [:: ue] X) perm_cons perm_catC.
  by rewrite (perm_uniq P).
have [|||L pL] := @blue_path (compl G) good u0 ue ge X mid (odd m) _ _ hm _ uX.
- by rewrite sX half_gt0.
- by apply/allP.
- by rewrite sX odd_double_half addn3; apply: leq_trans ms _; rewrite /u /= size_rcons.
by rewrite sX odd_double_half => mL; exists L.
Qed.

End Step.

(** The theorem, by induction on [n], with paths as sequences. *)
Lemma gg_paths n : forall (G : sgraph) m, 2 <= m <= n -> n + m./2 - 1 <= #|G| ->
  has_path G n \/ has_path (compl G) m.
Proof.
elim: n => [|n IH] G m /andP[m2 mn] hG; first by have := leq_trans m2 mn.
case: (ltnP n 2) => n2.
  (* [n = m = 2]: an edge or a non-edge. *)
  case: n n2 IH mn hG => [|[|//]] _ _ mn hG; first by have := leq_trans m2 mn.
  move: hG; have -> : m = 2 by apply/eqP; rewrite eqn_leq mn m2.
  move=> /card_gt1P[x [y [_ _ xy]]].
  by case: (boolP (x -- y)) => e; [left|right]; exists [:: x; y]; rewrite //= ?complE ?inE ?xy ?e.
rewrite addSn subSS subn0 in hG.
have key (H : sgraph) : has_path H n -> n + m./2 <= #|H| -> m <= n.+1 ->
    has_path H n.+1 \/ has_path (compl H) m.
  case=> s ps ns hH hm; have := @gg_step H (take n s) m (seq_simple_path_take (ltnW n2) ps).
  by rewrite size_takel // m2; apply.
case: (ltnP m n.+1) => mn'.
  (* [m <= n]: a red path on [n] vertices, by the case [(n, m)]. *)
  have [|red|blue] := IH G m _ (leq_trans (leq_subr 1 _) hG); first by rewrite m2.
    exact: key red hG mn.
  by right.
(* [m = n + 1]: a path on [n] vertices of one colour, by the case [(n, n)]. *)
have mE : m = n.+1 by apply/eqP; rewrite eqn_leq mn mn'.
have [||red|blue] := IH G n _ (_ : n + n./2 - 1 <= #|G|); first by rewrite n2 leqnn.
- by rewrite (leq_trans (leq_subr 1 _)) // (leq_trans _ hG) // leq_add2l half_leq // ltnW.
- exact: key red hG mn.
have [b|r] := key (compl G) blue hG mn; first by right; rewrite mE.
by left; rewrite -mE; apply: has_path_compl2.
Qed.

(** The Gerencser-Gyarfas theorem. *)
Theorem gerencser_gyarfas (G : sgraph) (n m : nat) :
  2 <= m <= n -> n + m./2 - 1 <= #|G| ->
  subgraph (path_graph n) G \/ subgraph (path_graph m) (compl G).
Proof.
move=> hm hG; have := gg_paths hm hG; case/andP: hm => m2 mn.
have n0 : 0 < n by apply: leq_trans mn; apply: ltnW.
by case=> -[s ps sk]; [left|right]; apply: subgraph_path_graph_le ps; rewrite // (leq_trans _ m2).
Qed.

(** Every 2-colouring of the edges of [K_(3l-1)] has a monochromatic path on [2l] vertices. *)
Corollary path_ramsey_upper (l : nat) : 0 < l ->
  ramsey_arrows 'K_(3 * l - 1) 2 (fun _ : 'I_1 => path_graph (2 * l)).
Proof.
move=> l0; apply/ramsey_arrows_pathsP => r; apply: gerencser_gyarfas.
  by rewrite leqnn andbT mul2n -addnn (leq_add l0 l0).
have -> : (2 * l)./2 = l by rewrite mul2n half_double.
by rewrite card_ord -[X in _ + X]mul1n -mulnDl.
Qed.
