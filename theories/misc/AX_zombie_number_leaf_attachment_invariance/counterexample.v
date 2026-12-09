(** * A graph whose zombie number decreases when a pendant vertex is added

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_retry/2008.03587__00/output.md
(gpt-6-astra): same graphs and survivor strategies, with the analytic case analyses replaced by
computations on natural numbers (see tables.v).

The graph G has 59 vertices: a path 0 - 1 - ... - 10 and three cycles A, B, C of lengths 25,
17 and 9 attached at the vertices 0, 2 and 4 (A = 0, 11, ..., 34; B = 2, 35, ..., 50;
C = 4, 51, ..., 58).  The graph H is G with a new vertex 59 adjacent to 10.  Then:
- two zombies do not win on G: for every placement, the survivor can start on one of the
  cycles, two steps or more ahead of both zombies and at most half the cycle ahead, and run
  along it in one direction (six strategies, checked with [ring_escape2]);
- two zombies, placed at 0 and 59, win on H within 18 rounds (checked with [win_zombies_win]),
  and one zombie does not win on H (by the same survivor strategies, [ring_escape1]).
So z(H) = 2 while z(G) is not 2, which contradicts the statement: z(G) exists
([zombie_number_exists]), and the statement gives z(G) = z(H). *)

From GraphTheory Require Import digraph sgraph.
From GC.GraphLib Require Import misc(ord_all2).
From GC.misc.AX_zombie_number_leaf_attachment_invariance Require main.
From GC.misc.AX_zombie_number_leaf_attachment_invariance Require Import game tables.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation zombie_number := main.zombie_number.
Abbreviation pendant_extension := main.pendant_extension.

(** ** The graphs *)

Definition ringA : seq nat := 0 :: iota 11 24.
Definition ringB : seq nat := 2 :: iota 35 16.
Definition ringC : seq nat := 4 :: iota 51 8.
Definition rings : seq (seq nat) := [:: ringA; ringB; ringC].

Definition ring_edges (r : seq nat) : seq (nat * nat) :=
  [seq (nth 0 r i, nth 0 r (i.+1 %% size r)) | i <- iota 0 (size r)].

Definition esG : seq (nat * nat) :=
  [seq (i, i.+1) | i <- iota 0 10] ++ flatten [seq ring_edges r | r <- rings].
Definition esH : seq (nat * nat) := (10, 59) :: esG.

Abbreviation G := (edge_list_graph 59 esG).
Abbreviation H := (edge_list_graph 60 esH).

Definition NG : seq (seq nat) := Eval vm_compute in [seq nbrs_spec 59 esG v | v <- iota 0 59].
Definition NH : seq (seq nat) := Eval vm_compute in [seq nbrs_spec 60 esH v | v <- iota 0 60].
Definition DG : seq (seq nat) := Eval vm_compute in dist_table 59 NG.
Definition DH : seq (seq nat) := Eval vm_compute in dist_table 60 NH.

Lemma NG_ok : NG == [seq nbrs_spec 59 esG v | v <- iota 0 59].
Proof. by vm_compute. Qed.

Lemma NH_ok : NH == [seq nbrs_spec 60 esH v | v <- iota 0 60].
Proof. by vm_compute. Qed.

Lemma DG_ok : dist_ok 59 NG DG.
Proof. by vm_compute. Qed.

Lemma DH_ok : dist_ok 60 NH DH.
Proof. by vm_compute. Qed.

(** ** H is G plus a pendant vertex *)

Lemma nbrsGH : all (fun x => all (fun y => (y \in nbrs NH x) ==
  if (x < 59) && (y < 59) then y \in nbrs NG x
  else ((x == 59) && (y == 10)) || ((x == 10) && (y == 59))) (iota 0 60)) (iota 0 60).
Proof. by vm_compute. Qed.

Definition f (x : add_node G [set inord 10]) : H :=
  if x is Some i then widen_ord (leqnSn 59) i else ord_max.

Definition g (y : H) : add_node G [set inord 10] := insub (val y).

Lemma pendant_GH : pendant_extension G H.
Proof.
apply: (main.pendant_step (main.pendant_refl (inhabits diso_id))).
apply: inhabits; apply: (@Diso' _ _ f g).
- by case=> [i|]; rewrite /g /= ?valK ?insubN.
- move=> y; rewrite /g; case: insubP => [i _ vi | yn]; apply/val_inj => //=.
  by apply/eqP; rewrite eqn_leq leqNgt yn -ltnS ltn_ord.
move=> x y; rewrite (edgeE NH_ok) (eqP (ord_all2 (f x) (f y) nbrsGH)).
case: x y => [i|] [j|] /=; rewrite ?(edgeE NG_ok) ?ltn_ord //.
- by rewrite -[_ -- _]/(i \in [set inord 10]) inE -val_eqE /= inordK // andbT andbF.
- by rewrite -[_ -- _]/(j \in [set inord 10]) inE -val_eqE /= inordK // orbF.
Qed.

(** ** Survivor strategies *)

(** The six strategies: the three cycles, run along in both directions. *)
Definition opts : seq (seq nat) := rings ++ [seq head 0 r :: rev (behead r) | r <- rings].

Lemma rings_okG : all (ring_ok 59 NG DG) opts.
Proof. by vm_compute. Qed.

Lemma rings_okH : all (ring_ok 60 NH DH) opts.
Proof. by vm_compute. Qed.

(** Every placement of two zombies on G, and of one zombie on H, is beaten by a strategy. *)
Lemma coverG : covered2 59 (good 59 DG opts).
Proof. by vm_compute. Qed.

Lemma coverH : covered1 60 (good 60 DH opts).
Proof. by vm_compute. Qed.

Lemma G_no_win2 : ~ main.zombies_win G 2.
Proof. exact (ring_escape2 NG_ok DG_ok rings_okG coverG). Qed.

Lemma H_no_win1 : ~ main.zombies_win H 1.
Proof. exact (ring_escape1 NH_ok DH_ok rings_okH coverH). Qed.

Lemma H_no_win0 : ~ main.zombies_win H 0.
Proof.
apply: (ring_escape NH_ok DH_ok rings_okH) => Z0.
by exists ord0, ord0 => -[].
Qed.

(** ** Two zombies at 0 and 59 win on H *)

Lemma winH : win NH DH 18 [seq (0, 59, s) | s <- iota 0 60].
Proof. by vm_compute. Qed.

Lemma H_win2 : main.zombies_win H 2.
Proof. exact: (win_zombies_win NH_ok DH_ok (a := ord0) (b := ord_max) winH). Qed.

Lemma H_number : zombie_number H 2.
Proof.
split; first exact: H_win2.
by case=> [|[|//]] _; [exact H_no_win0 | exact H_no_win1].
Qed.

(** ** Disproof *)

Theorem disproof : ~ main.AX_zombie_number_leaf_attachment_invariance.
Proof.
move=> S; apply: (zombie_number_exists (G := G)) => z zG.
have := S G H (edge_list_connected NG_ok DG_ok) _ pendant_GH z 2 zG H_number.
rewrite card_ord => /(_ isT) z2.
by case: zG; rewrite -z2 => /G_no_win2.
Qed.
