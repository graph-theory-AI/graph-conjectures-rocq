(** * Long induced paths between non-adjacent vertices of K_5 box C_m

Let m >= 5 be odd and x = (alpha, i), y = (beta, j) be non-adjacent vertices of [KC m].  Up to
exchanging x and y, the level j is i + m - q (mod m) with 1 <= q <= (m - 1) / 2, and alpha != beta
if q = 1.  Then x and y are the ends of an induced path P_0, ..., P_m, so that adding the edge xy
creates an induced cycle of length m + 1 [nonedge_copy].

The path goes up from level i to level i + m - q and makes q horizontal steps, at the relative
levels 1, 2, ..., q - 1 and q + 1.  The positions p are cut into blocks [blk p]: block r < q - 1
consists of the positions 2r, 2r + 1, block q - 1 of the positions 2q - 2, 2q - 1, 2q, and block
q of the positions 2q + 1, ..., m.  The vertex P_p lies at the relative level [lvl p] = p - blk p,
in the column [col (blk p)], where the columns of blocks 0 and q are alpha and beta, and the
other blocks use three other columns in turn.  Two blocks containing adjacent levels have distinct
columns [col_neq], which prevents chords. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From GC.GraphLib Require Import misc(cycle_edge).
From GC.extremal.AX_induced_even_cycle_saturation_edge_addition Require Import graph.
From GC.extremal.AX_induced_even_cycle_saturation_edge_addition Require main.
From mathcomp Require Import boot zify_ssreflect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation has_induced_copy := main.has_induced_copy.

(** For k < 3, the k-th column among a + 1, ..., a + 4 (mod 5) other than b. *)
Definition gamma (a b : 'I_5) (k : nat) : 'I_5 :=
  Ordinal (ltn_pmod (a + k.+1 + ((b + 5 - a) %% 5 <= k.+1)) (isT : 0 < 5)).

Lemma gamma_neq a b k k' : k < 3 -> k' < 3 ->
  [/\ gamma a b k != a, gamma a b k != b & (gamma a b k == gamma a b k') = (k == k')].
Proof.
move=> lk lk'; have la := ltn_ord a; have lb := ltn_ord b.
by rewrite -!val_eqE /=; split; case: leqP; try case: leqP; lia.
Qed.

Section Path.
Variable m : nat.
Hypothesis m5 : 4 < m.
Variables (alpha beta : 'I_5) (i j : 'I_m) (q : nat).
Hypotheses (q_pos : 0 < q) (q_lt : q.*2 < m) (hj : j = (i + (m - q)) %% m :> nat).
Hypothesis q1 : q = 1 -> alpha != beta.

Fact m_pos : 0 < m. Proof. lia. Qed.

(** The block and the relative level of the position p. *)
Definition blk p := if p <= q.*2 then minn p./2 q.-1 else q.
Definition lvl p := p - blk p.

Definition col r := if r == 0 then alpha else if r == q then beta else gamma alpha beta (r %% 3).

Definition P p : KC m := (col (blk p), ord m_pos (i + lvl p)).

Ltac arith := rewrite /lvl /blk; repeat case: ifP => ?; lia.

Lemma blk_le p : blk p <= q.                                 Proof. arith. Qed.
Lemma lvl_le p : p <= m -> lvl p <= m - q.                   Proof. arith. Qed.
Lemma lvl_mono u v : u <= v -> lvl u <= lvl v.               Proof. arith. Qed.
Lemma blk_mono u v : u <= v -> blk u <= blk v.               Proof. arith. Qed.

Lemma lvl_eq u v : u < v <= m -> lvl u = lvl v -> v = u.+1 /\ blk v = (blk u).+1.
Proof. arith. Qed.

Lemma lvl_next u : u < m ->
  lvl u.+1 = lvl u /\ blk u.+1 = (blk u).+1 \/ lvl u.+1 = (lvl u).+1 /\ blk u.+1 = blk u.
Proof. arith. Qed.

Lemma lvl_succ u v : u < v <= m -> lvl v = (lvl u).+1 -> blk u = blk v -> v = u.+1.
Proof. arith. Qed.

Lemma blk_jump u v : u < v <= m -> lvl v = (lvl u).+1 -> blk u < blk v ->
  blk v <= (blk u).+2 /\ (blk v = q -> blk u = q.-1).
Proof. arith. Qed.

Lemma lvl_wrap u v : u < v <= m -> (lvl v).+1 = lvl u + m ->
  u = 0 /\ v = m /\ q = 1.
Proof. arith. Qed.

Lemma blk0 : blk 0 = 0.               Proof. arith. Qed.
Lemma lvl0 : lvl 0 = 0.               Proof. arith. Qed.
Lemma blkm : blk m = q.               Proof. arith. Qed.
Lemma lvlm : lvl m = m - q.           Proof. arith. Qed.

(** Blocks containing adjacent levels have distinct columns. *)
Lemma col_neq r r' : r < r' <= q -> r' <= r.+2 -> (r' = q -> r = q.-1) -> col r != col r'.
Proof.
move=> w le2 hq; have l3 k : k %% 3 < 3 by rewrite ltn_mod.
have [_ gB gI] := gamma_neq alpha beta (l3 r) (l3 r').
have [gA _ _] := gamma_neq alpha beta (l3 r') (l3 r').
have [r'0 rq] : (r' == 0) = false /\ (r == q) = false by lia.
rewrite /col r'0; case: (r =P 0) => [r0 | _].
  by case: (r' =P q) => [r'q | _]; [apply: q1; lia | rewrite eq_sym].
rewrite rq.
by case: (r' =P q) => _; [exact: gB | rewrite gI; lia].
Qed.

Lemma lvl_ord_eq u v : u <= v <= m ->
  (ord m_pos (i + lvl u) == ord m_pos (i + lvl v)) = (lvl u == lvl v).
Proof.
move=> /andP [uv vm]; have := lvl_mono uv; have := lvl_le vm.
by move=> *; rewrite ord_eq ?eqn_add2l //; lia.
Qed.

(** Two positions u < v are adjacent exactly if v = u + 1. *)
Lemma P_edge u v : u < v <= m -> P u -- P v = (v == u.+1).
Proof.
move=> w; have [uv vm] := andP w; have uvm : u <= v <= m by lia.
have := lvl_mono (ltnW uv); have := lvl_le vm; have := blk_le u; have := blk_le v.
move=> bv bu lv mono.
rewrite KC_edge /= (lvl_ord_eq uvm); case: (v =P u.+1) => [ev | nv].
  subst v; have um : u < m by lia.
  case: (lvl_next um) => [[e b] | [e b]].
    have cn : col (blk u) != col (blk u.+1) by apply: col_neq; lia.
    by rewrite e eqxx (negbTE cn).
  by rewrite b eqxx e ord_adj ?eqxx //; lia.
have ne : lvl u != lvl v by apply/eqP => /(lvl_eq w) [].
have wa : i + lvl u < i + lvl v < i + lvl u + m by lia.
rewrite (negbTE ne) andFb orbF (ord_adj _ wa).
case: (col (blk u) =P col (blk v)) => //= ec; apply/negP => adj.
have : col (blk u) != col (blk v); last by rewrite ec eqxx.
case/orP: adj => /eqP adj.
  have bl : blk u < blk v.
    by have := blk_mono (ltnW uv); have := @lvl_succ u v w; lia.
  have [b2 bq] : blk v <= (blk u).+2 /\ (blk v = q -> blk u = q.-1) by apply: blk_jump; lia.
  by apply: col_neq; lia.
have [u0 [vm' q1']] : u = 0 /\ v = m /\ q = 1 by apply: lvl_wrap; lia.
by rewrite u0 vm' blk0 blkm; apply: col_neq; lia.
Qed.

Lemma P_eq u v : u <= m -> v <= m -> (P u == P v) = (u == v).
Proof.
wlog uv : u v / u <= v.
  by move=> H um vm; case: (leqP u v) => [|/ltnW] uv; [|rewrite eq_sym [u == v]eq_sym]; apply: H.
move=> um vm; case: (ltngtP u v) => [lt | ? | ->]; [| lia | by rewrite !eqxx].
have [uvm uvm'] : u < v <= m /\ u <= v <= m by lia.
apply/negbTE/eqP => e; have := P_edge uvm; rewrite e sg_irrefl.
have : (P u).2 == (P v).2 by rewrite e.
by rewrite /= (lvl_ord_eq uvm') => /eqP /(lvl_eq uvm) [-> _]; rewrite eqxx.
Qed.

Lemma P_mono (u v : 'I_m.+1) :
  (P u : add_edge (P 0) (P m)) -- P v = (u : cycle_graph m.+1) -- v.
Proof.
wlog uv : u v / u <= v.
  by move=> H; case: (leqP u v) => [|/ltnW] uv; [|rewrite [LHS]sg_sym [RHS]sg_sym]; apply: H.
case: (ltngtP u v) => [lt | ? | /val_inj ->]; [| lia | by rewrite !sg_irrefl].
have um : u <= m := ltn_ord u.
have vm : v <= m := ltn_ord v.
have uvm : u < v <= m by rewrite lt.
have n1 : 1 < m.+1 by lia.
by rewrite (cycle_edge _ _ n1) /edge_rel /= (P_edge uvm) !P_eq //; lia.
Qed.

Lemma path_copy : has_induced_copy (@add_edge (KC m) (alpha, i) (beta, j)) (cycle_graph m.+1).
Proof.
have <- : P 0 = (alpha, i).
  rewrite /P blk0 lvl0 /col eqxx; congr pair; apply: val_inj.
  by rewrite /= addn0 modn_small.
have <- : P m = (beta, j).
  have q0 : (q == 0) = false by lia.
  by rewrite /P blkm lvlm /col q0 eqxx; congr pair; apply: val_inj; rewrite /= hj.
constructor; apply: (@ISubgraph _ _ (fun u : cycle_graph m.+1 => P u : add_edge (P 0) (P m))).
  by move=> u v /eqP; rewrite (P_eq (ltn_ord u) (ltn_ord v)) => /eqP /val_inj.
exact: P_mono.
Qed.

End Path.

(** Every non-edge xy of [KC m], m odd, is the pair of ends of an induced path on m + 1
    vertices. *)
Theorem nonedge_copy m : 4 < m -> odd m -> forall x y : KC m, x != y -> ~~ x -- y ->
  has_induced_copy (add_edge x y) (cycle_graph m.+1).
Proof.
move=> m5 odd_m; have m_pos : 0 < m by lia.
suff key (x y : KC m) : ~~ x -- y -> m < ((y.2 + m - x.2) %% m).*2 ->
    has_induced_copy (add_edge x y) (cycle_graph m.+1).
  move=> x y nxy nadj.
  have ne2 : x.2 != y.2 :> nat.
    apply: contra nadj => /eqP/val_inj e; rewrite KC_edge e eqxx sg_irrefl andbF /=.
    by apply: contraNneq nxy => e1; case: x y e e1 => [? ?] [? ?] /= -> ->.
  have [k mk] : exists k, m = k.*2.+1 by exists m./2; rewrite -[m in LHS]odd_double_half odd_m.
  have lx := ltn_ord x.2; have ly := ltn_ord y.2.
  case: (ltnP m ((y.2 + m - x.2) %% m).*2) => big; first exact: key.
  have : has_induced_copy (add_edge y x) (cycle_graph m.+1).
    apply: key; first by rewrite sg_sym.
    have hA : y.2 + m - x.2 < m.*2 by lia.
    have hB : x.2 + m - y.2 < m.*2 by lia.
    move: big; rewrite (mod_double hA) (mod_double hB).
    by case: (ltnP (y.2 + m - x.2) m); case: (ltnP (x.2 + m - y.2) m); lia.
  by case=> h; constructor; exact: isubgraph_comp h (iso_isubgraph (add_edge_sym _ _)).
case: x y => [a i] [b j] /= nadj big.
have li := ltn_ord i; have lj := ltn_ord j.
set d := (j + m - i) %% m in big.
have dE : d = if j + m - i < m then j + m - i else j + m - i - m.
  by rewrite /d mod_double //; lia.
have dm : d < m by rewrite dE; case: ifP; lia.
apply: (@path_copy m m5 a b i j (m - d)); try lia.
  have h : i + d < m.*2 by lia.
  rewrite subKn ?(ltnW dm) // (mod_double h) dE.
  by case: (ltnP (j + m - i) m) => ?; case: ifP; lia.
move=> q1; apply: contraNneq nadj => ab; have m1 : 1 < m by lia.
rewrite KC_edge /= ab eqxx /= (cycle_edge _ _ m1) andbF orbF.
by move: dE; case: (ltnP (j + m - i) m); lia.
Qed.
