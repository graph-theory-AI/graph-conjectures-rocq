(** * A layered Cayley digraph

For a finite group [gT], elements [a], [b] of [gT] and an odd number [k = 2n + 3] of layers,
[layered a b n] is the digraph on [gT * 'Z_k] with arcs (x, i) -> (x a, i + 1) and
(x, i) -> (x b, i + 1), i.e. the Cayley digraph of gT x Z_k for the generators (a, 1) and (b, 1).
It is vertex transitive; it is connected when a is an involution and a, b generate gT; and the
lengths of its directed cycles are multiples of k. *)

From GraphTheory Require Import preliminaries digraph sgraph.
From GC.GraphLib Require Import digraph(connect_underlying).
From GC.digraph.AX_vertex_transitive_digraph_linear_perimeter_gap Require main.
From mathcomp Require Import boot fingroup perm ssralg zmodp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.

Abbreviation underlying := main.underlying.
Abbreviation dicycle := main.dicycle.
Abbreviation vertex_transitive := main.vertex_transitive.

Section Layered.
Variables (gT : finGroupType) (a b : gT) (n : nat).

Local Open Scope group_scope.

(** The arcs of the digraph. *)
Definition layered_rel : rel (gT * 'Z_(n.*2.+3)) :=
  fun u v => ((v.1 == u.1 * a) || (v.1 == u.1 * b)) && (v.2 == u.2 + 1)%R.

Definition layered : diGraph := DiGraph layered_rel.

Lemma layeredE (u v : layered) :
  u -- v = ((v.1 == u.1 * a) || (v.1 == u.1 * b)) && (v.2 == u.2 + 1)%R.
Proof. by []. Qed.

Lemma card_layered : #|layered| = (#|gT| * n.*2.+3)%N.
Proof. by rewrite card_prod card_ord. Qed.

(** ** Vertex transitivity: left translations of gT and translations of Z_k *)

Definition shift (c : gT) (d : 'Z_(n.*2.+3)) (u : layered) : layered := (c * u.1, (u.2 + d)%R).

Lemma shift_inj c d : injective (shift c d).
Proof. by move=> [x i] [y j] /pair_equal_spec[/mulgI/= -> /addIr/= ->]. Qed.

(** The map (x, i) |-> (c x, i + d) is an automorphism. *)
Lemma shift_arc c d u v : shift c d u -- shift c d v = u -- v.
Proof.
by rewrite !layeredE /= -!mulgA !(inj_eq (mulgI c)) addrAC (inj_eq (addIr d)).
Qed.

Lemma layered_vertex_transitive : vertex_transitive layered.
Proof.
apply/forallP => -[x i]; apply/forallP => -[y j]; apply/existsP.
exists (perm (@shift_inj (y * x^-1) (j - i)%R)).
rewrite permE /shift /= mulgKV subrKC eqxx andbT inE.
by apply/forallP => u; apply/forallP => v; rewrite !permE shift_arc.
Qed.

(** ** Lengths of directed cycles: multiples of k *)

(** Along a path, the layer increases by one at each arc. *)
Lemma path_layer (v : layered) q :
  path (--) v q -> (last v q).2 = (v.2 + (size q)%:R)%R.
Proof.
elim: q v => [|w q IH] v /=; first by rewrite addr0.
by case/andP => /andP[_ /eqP vw] /IH ->; rewrite vw mulrS addrA.
Qed.

Lemma dicycle_dvd (c : seq layered) : dicycle c -> n.*2.+3 %| size c.
Proof.
case: c => [//|v q] /andP[_ /andP[/path_layer + _]].
rewrite last_rcons size_rcons => /eqP; rewrite -{1}[v.2]addr0 (inj_eq (addrI _)) eq_sym.
by rewrite Zp_nat -val_eqE.
Qed.

(** ** Connectivity *)

Abbreviation reach := (connect (@edge_rel layered)).

Hypothesis aa : a * a = 1.

(** Following arcs labelled a, as a^2 = 1, (x, i) reaches (x, i + 2t). *)
Lemma reach_double x i t : reach (x, i) (x, (i + (t.*2)%:R)%R).
Proof.
elim: t => [|t IH]; first by rewrite addr0.
apply: connect_trans IH _; rewrite doubleS !mulrSr !addrA.
apply: (connect_trans (y := (x * a, (i + (t.*2)%:R + 1)%R))); apply: connect1.
  by rewrite layeredE /= !eqxx.
by rewrite layeredE /= -mulgA aa mulg1 !eqxx.
Qed.

(** As k is odd, every layer is reachable within each copy of gT. *)
Lemma reach_layer x i j : reach (x, i) (x, j).
Proof.
have one i' : reach (x, i') (x, (i' + 1)%R).
  have := reach_double x i' n.+2.
  by rewrite -[(n.+2).*2]/((n.*2.+3).+1) mulrSr pchar_Zp // add0r.
have -> : j = (i + (val (j - i)%R)%:R)%R by rewrite natr_Zp subrKC.
elim: (val _) => [|m IH]; first by rewrite addr0.
by apply: connect_trans IH _; rewrite mulrSr addrA.
Qed.

Hypothesis gen : <<[set a; b]>> = [set: gT].

(** The set of g such that (x, i) reaches (x g, i) is a subgroup of gT containing a and b. *)
Lemma reach_mul x i g : reach (x, i) (x * g, i).
Proof.
pose C := [set g | [forall u : layered, reach u (u.1 * g, u.2)]].
have C_group : group_set C.
  apply/group_setP; split => [|g1 g2]; rewrite !inE.
    by apply/forallP => -[y j]; rewrite mulg1.
  move=> /forallP C1 /forallP C2; apply/forallP => u.
  by apply: connect_trans (C1 u) _; rewrite mulgA; exact: (C2 (_, _)).
have : g \in Group C_group.
  move: (in_setT g); rewrite -gen; apply/subsetP; rewrite gen_subG.
  apply/subsetP => h /set2P[]-> /[!inE]; apply/forallP => -[y j];
    apply: connect_trans (reach_layer _ (j + 1)%R _); apply: connect1;
    by rewrite layeredE /= !eqxx ?orbT.
by rewrite inE => /forallP/(_ (x, i)).
Qed.

(** All vertices are reachable from (1, 0), so the underlying graph is connected. *)
Lemma layered_connected : connected [set: underlying layered].
Proof.
have from1 (v : underlying layered) : connect (--) ((1, 0%R) : underlying layered) v.
  apply: (@connect_underlying layered); case: v => x i; apply: connect_trans (reach_layer x 0%R i).
  by have := reach_mul 1 0%R x; rewrite mul1g.
by apply: connectedTI => u v; apply: connect_trans (from1 v); rewrite sconnect_sym.
Qed.

End Layered.
