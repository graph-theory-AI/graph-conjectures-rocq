(** * The graph K_5 box C_m

[KC m] is the cartesian product of the complete graph K_5 and of the cycle C_m.  Its vertices are
the pairs (a, l) of a column a < 5 and a level l < m; two of them are adjacent if they lie in one
column at adjacent levels (a vertical edge) or at the same level (a horizontal edge).

Numbers r are read modulo n as vertices [ord n_pos r] of C_n.  For r < r' < r + n, they are
adjacent exactly if r' = r + 1 or r' = r + n - 1 [ord_adj]. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From GC.GraphLib Require Import misc.
From GC.extremal.AX_induced_even_cycle_saturation_edge_addition Require main.
From mathcomp Require Import boot zify_ssreflect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation cycle_graph := main.cycle_graph.

Section Mod.
Variable n : nat.

Lemma modSn r : (r %% n).+1 = r.+1 %[mod n].
Proof. by rewrite -addn1 modnDml addn1. Qed.

Lemma mod_double r : r < n.*2 -> r %% n = if r < n then r else r - n.
Proof.
move=> lt2; case: ltnP => [lt | le]; first exact: modn_small.
by rewrite -{1}(subnK le) modnDr modn_small; lia.
Qed.

Lemma eqn_mod_window r r' : r <= r' < r + n -> (r == r' %[mod n]) = (r == r').
Proof.
move=> /andP [le lt]; rewrite eq_sym eqn_mod_dvd //.
have [e|pos] := posnP (r' - r); first by rewrite e dvdn0; lia.
by rewrite gtnNdvd //; lia.
Qed.

Variable n_pos : 0 < n.

(** The vertex of C_n at position r modulo n. *)
Definition ord (r : nat) : 'I_n := Ordinal (ltn_pmod r n_pos).

Lemma ordK (u : 'I_n) : ord u = u.
Proof. by apply: val_inj; rewrite /= modn_small. Qed.

Lemma ord_mod r : ord (r %% n) = ord r.
Proof. by apply: val_inj; rewrite /= modn_mod. Qed.

Lemma ord_modS r : ord (r %% n).+1 = ord r.+1.
Proof. by apply: val_inj; rewrite /= modSn. Qed.

Lemma ord_eq r r' : r <= r' < r + n -> (ord r == ord r') = (r == r').
Proof. by move=> w; rewrite -val_eqE /= eqn_mod_window. Qed.

Lemma ord_adj r r' : r < r' < r + n ->
  (ord r : cycle_graph n) -- ord r' = (r' == r.+1) || (r'.+1 == r + n).
Proof.
move=> w; rewrite /edge_rel /= -val_eqE /=.
by rewrite !modSn -[r %% n in X in _ || X](modnDr r n) !eqn_mod_window; lia.
Qed.

End Mod.

(** ** The graph *)

Definition KC (m : nat) : sgraph := cartesian_product 'K_5 (cycle_graph m).

Lemma KC_edge m (x y : KC m) :
  x -- y = (x.1 == y.1) && (x.2 -- y.2) || (x.2 == y.2) && (x.1 != y.1).
Proof. by []. Qed.
