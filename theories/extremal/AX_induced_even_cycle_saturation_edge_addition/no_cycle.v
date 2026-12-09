(** * No induced cycle of length m + 1 in K_5 box C_m

Let m >= 5, n = m + 1 and f be an induced embedding of C_n in [KC m].  Positions are read modulo
n: F r = f (r mod n).  Two consecutive vertices F r, F (r + 1) form a vertical step (same column,
adjacent levels) or a horizontal step (same level, distinct columns) [step].
- No three consecutive vertices lie on one level: the first and the third would be adjacent
  [no_three].
- There are two horizontal steps: otherwise n consecutive vertices lie in one column, at distinct
  levels, whereas there are only m levels [column_window, two_horizontal].
- Hence some level l0 is unused: the end of a horizontal step has the level of its start, which
  is not the end of another horizontal step, so that at most n - 2 = m - 1 levels are used
  [unused_level].
- Cutting C_m at l0, the levels become heights in 0, ..., m - 2 [height]: a vertical step changes
  the height by one, a horizontal step keeps it.  Take a vertex of maximum height.  If both of its
  steps are vertical, its two neighbours coincide.  Otherwise, it lies on a horizontal step at the
  maximum height, whose outer neighbours are one level lower in two distinct columns: they are
  adjacent [no_cycle_contra]. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From GC.GraphLib Require Import misc(cycle_edge).
From GC.extremal.AX_induced_even_cycle_saturation_edge_addition Require Import graph.
From GC.extremal.AX_induced_even_cycle_saturation_edge_addition Require main.
From mathcomp Require Import boot zify_ssreflect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation induced_free := main.induced_free.

Section Height.
Variables (m l0 : nat).

(** Adjacency of the levels a, b < m in C_m. *)
Definition cyc a b := [|| b == a.+1, a == b.+1, b.+1 == a + m | a.+1 == b + m].

(** The height of the level l when C_m is cut at the level l0. *)
Definition height l := if l0 < l then l - l0.+1 else l + m - l0.+1.

Lemma height_step a b : l0 < m -> a < m -> b < m -> a != l0 -> b != l0 -> cyc a b ->
  height b = (height a).+1 \/ height a = (height b).+1.
Proof. by rewrite /cyc /height; case: ifP; case: ifP; lia. Qed.

Lemma height_inj a b : l0 < m -> a < m -> b < m -> height a = height b -> a = b.
Proof. by rewrite /height; case: ifP; case: ifP; lia. Qed.

End Height.

Section NoCycle.
Variable m : nat.
Hypothesis m5 : 4 < m.
Abbreviation n := m.+1.
Variable f : cycle_graph n ⇀ KC m.

Fact m1 : 1 < m. Proof. lia. Qed.

Definition F r : KC m := f (ord (ltn0Sn m) r).
Definition col r := (F r).1.
Definition lev r : nat := (F r).2.

Lemma F_mod r : F (r %% n) = F r.
Proof. by rewrite /F ord_mod. Qed.

Lemma F_modS r : F (r %% n).+1 = F r.+1.
Proof. by rewrite /F ord_modS. Qed.

Lemma FE r r' : col r = col r' -> lev r = lev r' -> F r = F r'.
Proof. by rewrite /col /lev; case: (F r) (F r') => [a l] [b l'] /= -> /val_inj ->. Qed.

Lemma F_inj r r' : F r = F r' -> r < r' + n -> r' < r + n -> r = r'.
Proof.
move=> /isubgraph_inj /eqP e w w'; move: e.
by case: (leqP r r') => le; [rewrite ord_eq | rewrite eq_sym ord_eq]; lia.
Qed.

Lemma F_adj r r' : F r -- F r' -> r < r' < r + n -> r' = r.+1 \/ r' = r + m.
Proof. by rewrite /F isubgraph_mono => e w; move: e; rewrite ord_adj //; lia. Qed.

Lemma hor_edge r r' : lev r = lev r' -> col r != col r' -> F r -- F r'.
Proof. by rewrite /lev /col KC_edge => /val_inj -> ->; rewrite eqxx orbT. Qed.

Lemma step r : col r = col r.+1 /\ cyc m (lev r) (lev r.+1) \/
  lev r = lev r.+1 /\ col r != col r.+1.
Proof.
have : F r -- F r.+1 by rewrite /F isubgraph_mono ord_adj; lia.
rewrite KC_edge (cycle_edge _ _ m1).
by case/orP => /andP [/eqP e h]; [left | right; rewrite /lev e].
Qed.

Lemma no_three r : lev r = lev r.+1 -> lev r.+1 = lev r.+2 -> False.
Proof.
move=> e1 e2; have : F r -- F r.+2.
  apply: hor_edge; first by rewrite e1.
  apply/eqP => ec; have /F_inj : F r = F r.+2 by apply: FE => //; rewrite e1.
  lia.
by move/F_adj; lia.
Qed.

Lemma column_window h : (forall k, 0 < k < n -> lev (h + k) != lev (h + k).+1) -> False.
Proof.
move=> vert; have colc k : k < n -> col (h.+1 + k) = col h.+1.
  elim: k => [|k IH] lt; first by rewrite addn0.
  rewrite -(IH (ltnW lt)) addnS; case: (step (h.+1 + k)) => [[-> _] // | [e _]].
  by have /negP[] := vert k.+1 lt; rewrite -addSnnS e.
pose g (k : 'I_n) : 'I_m := (F (h.+1 + k)).2.
have : injective g.
  move=> k k' /(congr1 val) e; have lk := ltn_ord k; have lk' := ltn_ord k'.
  apply: ord_inj; suff : h.+1 + k = h.+1 + k' by lia.
  by apply: F_inj; [apply: FE; rewrite // !colc | lia | lia].
by move/leq_card; rewrite !card_ord; lia.
Qed.

Definition hz r := lev r == lev r.+1.

Lemma two_horizontal : 1 < #|[set h : 'I_n | hz h]|.
Proof.
set H := [set _ | _]; rewrite ltnNge; apply/negP => /card_le1P le1.
have [h0 Hh0] : exists h0 : 'I_n, forall h, h \in H -> h = h0.
  case: (set_0Vmem H) => [-> | [h0 h0H]]; first by exists ord0 => h; rewrite inE.
  by exists h0 => h; rewrite (le1 _ h0H) inE => /eqP.
apply: (@column_window h0) => k /andP [k0 kn]; apply/negP => hk.
have : ord (ltn0Sn m) (h0 + k) \in H by rewrite inE /hz /lev /= F_mod F_modS.
move/Hh0/eqP; rewrite -[X in _ == X](ordK (ltn0Sn m)) eq_sym ord_eq; lia.
Qed.

Lemma unused_level : exists l0 : 'I_m, forall r, lev r != l0.
Proof.
set H := [set h : 'I_n | hz h]; set A := ~: [set ordS h | h in H].
have levS (h : 'I_n) : lev (ordS h) = lev h.+1 by rewrite /lev /= F_mod.
have levA (r : 'I_n) : exists2 r' : 'I_n, r' \in A & lev r' = lev r.
  case: (boolP (r \in A)) => [rA | ]; first by exists r.
  rewrite inE negbK => /imsetP [h hH ->]; move: hH; rewrite inE /hz => /eqP e.
  exists h; last by rewrite levS e.
  rewrite inE; apply/imsetP => [[h' h'H eh]]; move: h'H; rewrite inE /hz => /eqP e'.
  apply: (no_three e'); rewrite -levS -eh e.
  by rewrite eh /lev /= F_modS.
suff /existsP [l0 /forallP hl] : [exists l0 : 'I_m, [forall r : 'I_n, lev r != l0]].
  by exists l0 => r; have := hl (ord (ltn0Sn m) r); rewrite /lev /= F_mod.
apply: contraT => /existsPn hit.
have : [set: 'I_m] \subset [set (F r).2 | r : 'I_n in A].
  apply/subsetP => l _; have /forallPn [r] := hit l; rewrite negbK => /eqP rl.
  by have [r' r'A e] := levA r; apply/imsetP; exists r' => //; apply: val_inj; rewrite /= -rl -e.
move/subset_leq_card; rewrite cardsT card_ord => /leq_trans /(_ (leq_imset_card _ _)).
rewrite cardsCs setCK (card_imset _ (@ordS_inj _)) card_ord.
by have := two_horizontal; rewrite -/H; lia.
Qed.

Lemma no_cycle_contra : False.
Proof.
have [l0 unused] := unused_level.
pose L r := height m l0 (lev r).
have levm r : lev r < m by rewrite /lev.
have Lstep r : col r = col r.+1 -> cyc m (lev r) (lev r.+1) ->
    L r.+1 = (L r).+1 \/ L r = (L r.+1).+1.
  by move=> _; apply: height_step; rewrite ?unused.
have Linj r r' : L r = L r' -> lev r = lev r' by apply: height_inj.
have [r0 _ max0] := @arg_maxnP _ (ord0 : 'I_n) xpredT (fun r => L r) isT.
have Lmax r : L r <= L r0 by have := max0 (ord (ltn0Sn m) r) isT; rewrite /L /lev /= F_mod.
have flat a : L a.+1 = L r0 -> lev a.+1 = lev a.+2 -> col a.+1 != col a.+2 -> False.
  move=> top e c12.
  have [[c01 v01] | [e01 _]] := step a; last exact: no_three e01 e.
  have [[c23 v23] | [e23 _]] := step a.+2; last exact: no_three e e23.
  have L12 : L a.+2 = L a.+1 by rewrite /L e.
  have := Lstep _ c01 v01; have := Lstep _ c23 v23; have := Lmax a; have := Lmax a.+3.
  move=> *; have e03 : lev a = lev a.+3 by apply: Linj; lia.
  have /F_adj : F a -- F a.+3 by apply: hor_edge e03 _; rewrite c01 -c23.
  lia.
have [c ec] : exists c, c.+2 = r0 + n by exists (r0 + m.-1); lia.
have Mc : L c.+2 = L r0 by rewrite /L /lev ec -F_mod modnDr F_mod.
have [[c12 v12] | [e12 n12]] := step c.+1; last by apply: (flat c) => //; rewrite /L e12.
have [[c23 v23] | [e23 n23]] := step c.+2; last exact: (flat c.+1) Mc e23 n23.
have := Lstep _ c12 v12; have := Lstep _ c23 v23; have := Lmax c.+1; have := Lmax c.+3.
move=> *; have e13 : lev c.+1 = lev c.+3 by apply: Linj; lia.
have /F_inj : F c.+1 = F c.+3 by apply: FE => //; rewrite c12 c23.
lia.
Qed.

End NoCycle.

(** [KC m] has no induced cycle of length m + 1. *)
Theorem no_cycle m : 4 < m -> induced_free (KC m) (cycle_graph m.+1).
Proof. by move=> m5 [f]; exact: no_cycle_contra m5 f. Qed.
