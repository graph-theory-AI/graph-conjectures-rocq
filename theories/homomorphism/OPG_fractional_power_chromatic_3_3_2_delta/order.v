(** * The order of the vertices and the directions of the arcs

The vertices of [G] are ordered in three blocks: the vertices of type [true] outside [S], then
[S], then the vertices of type [false] outside [S] ([pos]).  An arc is forward ([dir = true])
if its tail comes before its head.  The arcs [x -> f x] from a vertex outside [S] to its parent
are the star arcs; the direction of a star arc is the type of its end outside [S].

[D t i] is the set of non-star arcs of direction [i] with tail or head [t].  Each edge at [t]
gives one arc of each direction at [t], so [#|D t i| <= #|N(t)|]; moreover the star arc at [t]
(the arc [t -> f t], or [p t -> t] for a full [t] in [S]) has direction [tau t], so
[#|D t i| + (tau t == i) <= Delta G] [card_D].  An arc is good if the type of its head differs
from its direction; the arcs from [S], and the arcs whose direction is not the type of their
tail, are good [good_auto]. *)

From GraphTheory Require Import preliminaries digraph sgraph dom.
From GC.homomorphism.OPG_fractional_power_chromatic_3_3_2_delta Require Import arcs hall.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Lexicographic order of [m * n + r] with [r < n]. *)
Lemma ltn_lex n m m' r r' : r < n -> r' < n ->
  (m * n + r < m' * n + r') = (m < m') || (m == m') && (r < r').
Proof.
move=> rn r'n; have lt k k' s s' : k < k' -> s < n -> k * n + s < k' * n + s'.
  move=> kk' sn; apply: leq_trans (leq_addr _ _); apply: leq_trans (_ : k.+1 * n <= _).
    by rewrite mulSnr ltn_add2l.
  by rewrite leq_mul2r kk' orbT.
case: (ltngtP m m') => [mm'|m'm|->]; first exact: lt; last by rewrite ltn_add2l.
by apply/negbTE; rewrite -leqNgt ltnW // lt.
Qed.

Lemma eq_lex n m m' r r' : r < n -> r' < n -> m * n + r = m' * n + r' -> m = m' /\ r = r'.
Proof.
move=> rn r'n e; have n0 : 0 < n by apply: leq_ltn_trans rn.
have := congr1 (divn^~ n) e; have := congr1 (modn^~ n) e.
by rewrite !modnMDl !divnMDl // !modn_small // !divn_small // !addn0.
Qed.

Section Order.
Variables (G : sgraph) (S : {set G}) (p f : G -> G) (tau : G -> bool).
Implicit Types (t h u v w x : G) (a b z : subdivision G 3) (i : bool).

Let Sf := [set s in S | full s].

Hypothesis stS : stable S.
Hypothesis pN : {in Sf, forall s, s -- p s}.
Hypothesis fS : forall x, x \notin S -> f x \in S.
Hypothesis fN : forall x, x \notin S -> x -- f x.
Hypothesis fp : {in Sf, forall s, f (p s) = s}.
Hypothesis T1 : {in Sf, forall s, tau s = tau (p s)}.
Hypothesis T2 : forall x, x \notin S -> full x ->
  exists2 w, x -- w & (w != f x) && (tau w != tau x).

Lemma stS' u v : u \in S -> v \in S -> ~~ u -- v.
Proof. by move=> uS vS; apply: (stableP _ stS). Qed.

Lemma pS s : s \in Sf -> p s \notin S.
Proof.
by move=> sf; apply: contraTN (pN sf) => psS; apply: stS' psS; case/setIdP: sf.
Qed.

(** ** Blocks and positions *)

Definition blk v : nat := if v \in S then 1 else if tau v then 0 else 2.

Definition pos v : nat := blk v * #|G| + enum_rank v.

Lemma pos_ltE u v :
  (pos u < pos v) = (blk u < blk v) || (blk u == blk v) && (enum_rank u < enum_rank v).
Proof. by apply: ltn_lex. Qed.

Lemma pos_inj : injective pos.
Proof.
move=> u v /eq_lex[]; rewrite ?ltn_ord // => _ /val_inj; exact: enum_rank_inj.
Qed.

Lemma pos_lt v : pos v < 3 * #|G|.
Proof.
apply: leq_trans (_ : (blk v).+1 * #|G| <= _); first by rewrite mulSnr ltn_add2l.
by rewrite leq_mul2r /blk; case: (v \in S); case: (tau v); rewrite ?orbT.
Qed.

(** ** Directions *)

Definition dir z : bool := pos (tl z) < pos (hd z).

Lemma dir_twin a : isarc a -> dir (twin a) = ~~ dir a.
Proof.
by move=> aA; rewrite /dir tl_twin hd_twin ltnNge leq_eqVlt (inj_eq pos_inj) tl_neq_hd.
Qed.

(** The order in which the arcs of direction [i] are coloured. *)
Definition key t i : nat := if i then pos t else 3 * #|G| - pos t.

Lemma key_inj i : injective (key^~ i).
Proof.
move=> t t'; case: i => e; apply: pos_inj => //; move: e; rewrite /key => e.
by rewrite -(subKn (ltnW (pos_lt t))) -(subKn (ltnW (pos_lt t'))) e.
Qed.

Lemma key_lt a : isarc a -> key (tl a) (dir a) < key (hd a) (dir a).
Proof.
move=> aA; rewrite /key; case: ifP => [//|/negbT].
rewrite /dir -leqNgt leq_eqVlt (inj_eq pos_inj) eq_sym tl_neq_hd //= => lt.
by apply: ltn_sub2l; [exact: pos_lt | exact: lt].
Qed.

(** ** Star arcs *)

Definition star z : bool := isarc z && (tl z \notin S) && (hd z == f (tl z)).

Lemma star_conflict a b : star a -> star b -> conflict a b -> a = b.
Proof.
move=> /andP[/andP[aA taS] /eqP ha] /andP[/andP[bA tbS] /eqP hb].
rewrite /conflict aA bA => /or3P[/eqP e|/eqP e|/eqP e].
- by apply: arc_inj; rewrite // ha hb e.
- by move: tbS; rewrite -e ha fS.
- by move: taS; rewrite -e hb fS.
Qed.

(** The star arc at [t] has direction [tau t]. *)
Lemma star_at t : t \notin S \/ t \in Sf ->
  exists a, [/\ star a, dir a = tau t & (tl a == t) || (hd a == t)].
Proof.
case=> [tS|tf].
  have [a [aA ta ha]] := arc_ex (fN tS); exists a; rewrite /star aA ta ha tS eqxx.
  split=> //; last by rewrite eqxx.
  by rewrite /dir ta ha pos_ltE /blk fS // (negbTE tS); case: (tau t).
have tS : t \in S by case/setIdP: tf.
have tp : p t -- t by rewrite sg_sym pN.
have [a [aA ta ha]] := arc_ex tp; exists a.
rewrite /star aA ta ha pS // fp // eqxx orbT T1 //; split=> //.
by rewrite /dir ta ha pos_ltE /blk (negbTE (pS tf)) tS; case: (tau (p t)).
Qed.

(** ** Good arcs *)

Definition good z : bool := tau (hd z) != dir z.

Lemma good_auto a : isarc a -> (tl a \in S) || (tau (tl a) != dir a) -> good a.
Proof.
move=> aA; have th := arc_adj aA; rewrite /good /dir pos_ltE /blk.
case: (boolP (tl a \in S)) => tS /=.
  have hS : hd a \notin S by apply: contraTN th => hS; apply: stS'.
  by rewrite (negbTE hS); case: (tau (hd a)).
by case: (boolP (hd a \in S)) => hS; case: (tau (tl a)); case: (tau (hd a));
  case: (enum_rank _ < _).
Qed.

(** A full vertex [t] outside [S] has a good non-star arc [t -> w] of direction [tau t]. *)
Lemma witness_arc t : t \notin S -> full t ->
  exists b, [/\ isarc b, tl b = t, ~~ star b, dir b = tau t & good b].
Proof.
move=> tS ft; have [w tw /andP[wf tw']] := T2 tS ft.
have [b [bA tb hb]] := arc_ex tw.
have db : dir b = tau t.
  rewrite /dir tb hb pos_ltE /blk (negbTE tS).
  by case: (w \in S); move: tw'; case: (tau t); case: (tau w).
exists b; split=> //; first by rewrite /star tb hb (negbTE wf) andbF.
by rewrite /good db hb.
Qed.

(** ** The arcs of a given direction at a vertex *)

Definition Darcs t i := [set b | [&& isarc b, dir b == i & (tl b == t) || (hd b == t)]].

Definition D t i := [set b in Darcs t i | ~~ star b].

Definition oth t b : G := if tl b == t then hd b else tl b.

Lemma oth_inj t i : {in Darcs t i &, injective (oth t)}.
Proof.
have twin_dir b b' : isarc b -> isarc b' -> tl b = t -> hd b' = t -> hd b = tl b' ->
    dir b' = ~~ dir b.
  move=> bA b'A tb hb' e; have -> : b' = twin b.
    by apply: arc_inj; rewrite ?isarc_twin ?tl_twin ?hd_twin ?tb.
  exact: dir_twin.
move=> b b'; rewrite !inE => /and3P[bA /eqP db tb] /and3P[b'A /eqP db' tb']; rewrite /oth.
have [btl|bt] := eqVneq (tl b) t; have [b'tl|b't] := eqVneq (tl b') t.
- by move=> e; apply: arc_inj => //; rewrite btl b'tl.
- move=> e; rewrite (negbTE b't) /= in tb'.
  have := twin_dir b b' bA b'A btl (eqP tb') e; rewrite db db'.
  by case: i {db db' twin_dir}.
- move=> e; rewrite (negbTE bt) /= in tb.
  have := twin_dir b' b b'A bA b'tl (eqP tb) (esym e); rewrite db db'.
  by case: i {db db' twin_dir}.
- move=> e; rewrite (negbTE bt) /= in tb; rewrite (negbTE b't) /= in tb'.
  by apply: arc_inj; rewrite // (eqP tb) (eqP tb').
Qed.

Lemma card_Darcs t i : #|Darcs t i| <= #|N(t)|.
Proof.
rewrite -(card_in_imset (@oth_inj t i)); apply: subset_leq_card.
apply/subsetP => _ /imsetP[b + ->]; rewrite inE => /and3P[bA _ tb]; rewrite in_opn /oth.
by case: ifP tb => [/eqP<- _|_ /= /eqP<-]; rewrite ?arc_adj // sg_sym arc_adj.
Qed.

Lemma card_D_relief t i : tau t = i -> t \notin S \/ t \in Sf -> #|D t i| < #|Darcs t i|.
Proof.
move=> ti /star_at[a [aS da ta]]; apply: proper_card; apply/properP; split.
  by apply/subsetP => b; rewrite inE => /andP[].
exists a; rewrite !inE ?aS ?andbF //.
by case/andP: aS => /andP[-> _] _; rewrite da ti eqxx ta.
Qed.

Lemma card_D t i : #|D t i| + (tau t == i) <= Delta G.
Proof.
have DD : #|D t i| <= #|Darcs t i| by apply/subset_leq_card/subsetP => b; rewrite inE => /andP[].
have Nd := deg_le t; have NDarcs := card_Darcs t i.
case: (eqVneq (tau t) i) => [ti|ti].
  2: by rewrite addn0; apply: leq_trans Nd; apply: leq_trans DD _.
rewrite addn1; case: (boolP ((t \notin S) || (t \in Sf))) => [/orP h|].
  by apply: leq_trans Nd; apply: leq_trans NDarcs; apply: card_D_relief.
rewrite negb_or negbK inE => /andP[tS]; rewrite tS /= => ft.
apply: leq_ltn_trans DD _; apply: leq_ltn_trans NDarcs _.
by rewrite ltn_neqAle ft Nd.
Qed.

End Order.
