(** * Three-colourable (0,2)-graphs are bipartite

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_opg/three_chromatic_0_2_graphs/output.md
(simplified: an orthogonal decomposition replaces the Laplacian, so that connectivity is never
used, and a parity of integer parts replaces the integrality argument).  The result is known
(Williamson, arXiv 2607.10125).

Proof.  Let [col] be a proper colouring of a (0,2)-graph [G] with colours in [Z/3].  Lift the
colour differences to [f x y = ±1] ([+1] if [col y = col x + 1]).  This function is
antisymmetric and takes the same sum along the two sides of every 4-cycle (a case analysis on
the colours), so it is a gradient [f x y = h y - h x] by the lemma of [gradient].  Then the
parity of the integer part of [h] is a proper 2-colouring.  Hence no (0,2)-graph has chromatic
number 3. *)

From GraphTheory Require Import digraph sgraph coloring.
From mathcomp Require Import boot algebra.
From GC.GraphLib Require Import chromatic.
From GC.chromatic.OPG_0_2_graphs_chromatic_number_3 Require main gradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Abbreviation zero_two_graph := main.zero_two_graph.

(** The difference [b - a] of two distinct colours of [Z/3], lifted to [1] or [-1]. *)
Definition step (a b : 'I_3) : int := if b == a + 1 then 1 else -1.

Lemma step_anti (a b : 'I_3) : a != b -> step b a = - step a b.
Proof. by case: a b => [[|[|[|//]]] ?] [[|[|[|//]]] ?]. Qed.

(** The two sides of a 4-cycle [a b c d] with consecutive distinct colours. *)
Lemma step_path (a b c d : 'I_3) : a != b -> b != c -> a != d -> d != c ->
  step a b + step b c = step a d + step d c.
Proof.
by case: a b c d => [[|[|[|//]]] ?] [[|[|[|//]]] ?] [[|[|[|//]]] ?] [[|[|[|//]]] ?].
Qed.

(** Adding [1] changes the parity of the integer part. *)
Lemma floor_parity (r : rat) : ((Num.floor (r + 1))%:~R : 'Z_2) != (Num.floor r)%:~R.
Proof. by rewrite floorDrz ?intr_int // floor1 intrD -subr_eq0 addrC addKr oner_eq0. Qed.

Theorem three_colourable_bipartite (G : sgraph) :
  zero_two_graph G -> (χ([set: G]) <= 3)%N -> (χ([set: G]) <= 2)%N.
Proof.
move=> zt /chi_leP[col /proper_coloringP colP]; apply/chi_leP.
pose f x y : rat := (step (col x) (col y))%:~R.
have [h hE] : exists h : G -> rat, forall x y, x -- y -> f x y = h y - h x.
  apply: (gradient.square_closed_gradient zt) => [x y xy | a b c d ab bc ad dc].
    by rewrite /f step_anti ?colP // intrN.
  by rewrite /f -!intrD (step_path (colP _ _ ab) (colP _ _ bc) (colP _ _ ad) (colP _ _ dc)).
exists (fun x => (Num.floor (h x))%:~R : 'Z_2); apply/proper_coloringP => x y xy.
move: (hE x y xy); rewrite /f /step; case: ifP => _ /eqP.
  by rewrite eq_sym subr_eq addrC => /eqP->; rewrite eq_sym floor_parity.
by rewrite -opprB intrN eqr_opp eq_sym subr_eq addrC => /eqP->; rewrite floor_parity.
Qed.

Theorem no_three_chromatic : ~ main.OPG_0_2_graphs_chromatic_number_3.
Proof.
by case=> G [zt chi3]; have := three_colourable_bipartite zt; rewrite chi3 => /(_ (leqnn 3)).
Qed.
