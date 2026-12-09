(** * The anti-directed 4-cycle is not Eulerian-avoidable

Let [F] be the anti-directed 4-cycle (arcs [0 -> 1], [0 -> 3], [2 -> 1], [2 -> 3]).  For [n > 0],
every nonempty subdigraph [H] of minimum out-degree 2 of [host n] (an Eulerian digraph of
minimum out-degree [n], see [host.v]) contains [F].  Hence [F] is not Eulerian-avoidable (take
[k = 2] and [n = d(2) + 1]).

Let [H] be a copy without [F], and [S_i] the set of the vertices of the layer [i] of [host n]
that are in [H].
- Following out-arcs from a vertex of [H] of last layer index (or of [B]), [H] has a vertex in
  [B], hence in the first layer: [S_0] is nonempty.
- Every vertex of [S_i] has two out-neighbours in [H], which are [e]-neighbours in [S_(i+1)].
- Every vertex of the last layer [S_M] has two out-neighbours [b1, b2] in [B]; two vertices
  of [S_M] with the same pair [(b1, b2)] would give a copy of [F].  Hence [|S_M| <= n * n = M].
- By [peel.v] and [words.v], [S_i] nonempty implies [|S_i| < |S_(i+1)|], so that, by downward
  induction, [|S_i| + (M - i) <= M].  For [i = 0], this contradicts [S_0] nonempty.

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_retry/2510.11311__04/output.md
(gpt-6-astra), simplified: the high-girth layers are given by one Cayley digraph of a group of
permutations of reduced words, the forest edge count is replaced by the peeling of [peel.v] and
the potential argument of [words.v], and the bottleneck bound counts ordered pairs. *)

From GraphTheory Require Import preliminaries sgraph digraph.
From GC.digraph.AX_c4_orientations_eulerian_avoidable Require main.
From GC.digraph.AX_c4_orientations_eulerian_avoidable Require Import words peel host.
From mathcomp Require Import boot finite_group.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GroupScope.

Abbreviation oriented := main.oriented.
Abbreviation underlying := main.underlying.
Abbreviation cycle_graph := main.cycle_graph.
Abbreviation subdigraph := main.subdigraph.
Abbreviation eulerian_avoidable := main.eulerian_avoidable.

(** ** The anti-directed 4-cycle *)

(** The arcs go from the even vertices to the odd ones. *)
Definition F : diGraph := DiGraph (fun i j : 'I_4 => ~~ odd i && odd j).

Lemma FE (i j : F) : i -- j = ~~ odd i && odd j.
Proof. by []. Qed.

Lemma F_oriented : oriented F.
Proof. by move=> i j; rewrite !FE => /andP[/negbTE -> _]; rewrite andbF. Qed.

Lemma F_c4 : inhabited (underlying F ≃ cycle_graph 4).
Proof.
constructor; apply: eq_diso.
by move=> [[|[|[|[|m]]]] Hm] [[|[|[|[|m']]]] Hm'].
Qed.

(** A copy of [F] in a loopless digraph. *)
Lemma F_copy (H : diGraph) (u u' v1 v2 : H) : (forall x : H, ~~ x -- x) ->
  u != u' -> v1 != v2 -> u -- v1 -> u -- v2 -> u' -- v1 -> u' -- v2 -> subdigraph F H.
Proof.
move=> loopless uu' v12 a1 a2 a1' a2'.
have ne (x y : H) : x -- y -> x != y by move=> xy; apply: contraTneq xy => ->; exact: loopless.
have us : uniq [:: u; v1; u'; v2].
  rewrite /= !inE !negb_or uu' v12.
  by rewrite (ne _ _ a1) (ne _ _ a2) (ne _ _ a2') eq_sym (ne _ _ a1').
exists (fun k : F => nth u [:: u; v1; u'; v2] k); split.
  by move=> i j /eqP; rewrite nth_uniq // => /eqP /val_inj.
by move=> [[|[|[|[|?]]]] ?] [[|[|[|[|?]]]] ?]; rewrite FE.
Qed.

(** ** Subdigraphs of minimum out-degree 2 of the host contain [F] *)

Section NoFreeCore.
Variables (n : nat) (H : diGraph) (f : H -> host n).
Hypotheses (n_gt0 : 0 < n) (f_inj : injective f) (f_hom : forall u v, u -- v -> f u -- f v).
Hypotheses (H_deg : main.min_outdeg_ge H 2) (H_free : ~ subdigraph F H).

Abbreviation M := (n * n)%N.
Abbreviation G := {perm (M.*2).-bseq 'I_n}.

Lemma two_out (u : H) : exists v1 v2, [/\ u -- v1, u -- v2 & v1 != v2].
Proof.
by have /card_gt1P[v1 [v2 [+ + v12]]] := H_deg u; rewrite !inE; exists v1, v2.
Qed.

Lemma H_loopless (x : H) : ~~ x -- x.
Proof. exact: contra (@f_hom x x) (host_loopless _). Qed.

(** The trace of [H] on the layer [i]. *)
Definition S (i : 'I_M.+1) : {set G} := [set p | (inr (i, p) : host n) \in codom f].

Lemma S0 (H_ne : 0 < #|H|) : S ord0 != set0.
Proof.
have [u0 _] := card_gt0P H_ne.
pose lay (x : host n) := if x is inr (i, _) then val i else M.+1.
have [u _ umax] := @arg_maxnP H u0 xpredT (fun u => lay (f u)) isT.
have [b fu] : exists b, f u = inl b.
  case fu: (f u) => [b|[i p]]; first by exists b.
  have [v [_ [uv _ _]]] := two_out u; have := umax v isT; move: (f_hom uv); rewrite fu.
  case/arc_inr => j ->; rewrite /lay /succ /=; case: ifP => iM /=.
    by rewrite inordK // ltnn.
  by rewrite ltnNge -ltnS ltn_ord.
have [v [_ [uv _ _]]] := two_out u; move: (f_hom uv); rewrite fu => /arc_inl[p fv].
by apply/set0Pn; exists p; rewrite inE; apply/codomP; exists v.
Qed.

Lemma S_succ (i : 'I_M.+1) p :
  i < M -> p \in S i -> 1 < #|[set q in S (inord i.+1) | e p q]|.
Proof.
rewrite inE => iM /codomP[u fu]; have [v1 [v2 [a1 a2 v12]]] := two_out u.
have hv v : u -- v -> exists2 q, f v = inr (inord i.+1, q) & e p q.
  move/f_hom; rewrite -fu => /arc_inr[j]; rewrite /succ iM => ->.
  by exists (p * sigma j) => //; apply/existsP; exists j.
have [q1 fv1 e1] := hv _ a1; have [q2 fv2 e2] := hv _ a2.
apply/card_gt1P; exists q1, q2; rewrite !inE e1 e2 !andbT; split.
- by apply/codomP; exists v1.
- by apply/codomP; exists v2.
- by apply: contraNneq v12 => q12; apply/eqP/f_inj; rewrite fv1 fv2 q12.
Qed.

(** A vertex [p] of the last layer is mapped to the pair of its two out-neighbours in [B]. *)
Lemma S_last : #|S ord_max| <= M.
Proof.
pose wit (p : G) (bb : 'I_n * 'I_n) := [exists u, [exists v1, [exists v2,
  [&& f u == inr (ord_max, p), u -- v1, u -- v2, f v1 == inl bb.1 & f v2 == inl bb.2]]]]
  && (bb.1 != bb.2).
pose h p := odflt (Ordinal n_gt0, Ordinal n_gt0) [pick bb | wit p bb].
have hw p : p \in S ord_max -> wit p (h p).
  rewrite inE => /codomP[u fu]; have [v1 [v2 [a1 a2 v12]]] := two_out u.
  have hv v : u -- v -> exists b, f v = inl b.
    by move/f_hom; rewrite -fu => /arc_inr[j ->]; rewrite /succ /= ltnn; exists j.
  have [b1 fv1] := hv _ a1; have [b2 fv2] := hv _ a2.
  rewrite /h; case: pickP => [bb //|/(_ (b1, b2)) /negbT/negP[]].
  apply/andP; split; last by apply: contraNneq v12 => /= b12; apply/eqP/f_inj; rewrite fv1 fv2 b12.
  apply/existsP; exists u; apply/existsP; exists v1; apply/existsP; exists v2.
  by rewrite -fu fv1 fv2 a1 a2 !eqxx.
have h_inj : {in S ord_max &, injective h}.
  move=> p p' /hw /andP[/existsP[u /existsP[v1 /existsP[v2 wp]]] b12].
  case/and5P: wp => /eqP fu a1 a2 /eqP fv1 /eqP fv2.
  move=> /hw /andP[/existsP[u' /existsP[w1 /existsP[w2 wp']]] _] hpp'.
  case/and5P: wp' => /eqP fu' a1' a2' /eqP fw1 /eqP fw2; rewrite -hpp' in fw1 fw2.
  have e1 : w1 = v1 by apply: f_inj; rewrite fv1 fw1.
  have e2 : w2 = v2 by apply: f_inj; rewrite fv2 fw2.
  rewrite {}e1 {}e2 in a1' a2'.
  apply/eqP; apply: contraT => pp'; case: H_free.
  apply: (F_copy H_loopless _ _ a1 a2 a1' a2').
    by apply: contraNneq pp' => uu'; move: fu'; rewrite -uu' fu => -[->].
  by apply: contraNneq b12 => v12; move: fv2; rewrite -v12 fv1 => -[->].
rewrite -(card_in_imset h_inj); apply: leq_trans (max_card _) _.
by rewrite card_prod card_ord.
Qed.

(** Downward induction on the layers, by [peel] and [cay_no_core]. *)
Lemma S_bound k (i : 'I_M.+1) : i + k = M -> S i != set0 -> #|S i| + k <= M.
Proof.
elim: k i => [|k IH] i ik Sn0.
  have -> : i = ord_max by apply/val_inj; rewrite /= -[RHS]ik addn0.
  by rewrite addn0; exact: S_last.
have iM : i < M by rewrite -[X in _ < X]ik addnS ltnS leq_addr.
have hP p : p \in S i -> 1 < #|[set q in S (inord i.+1) | e p q]| by exact: S_succ.
have [p pS] := set0Pn _ Sn0.
have RN0 : S (inord i.+1) != set0.
  by have /card_gt0P[q] := ltnW (hP p pS); rewrite inE => /andP[qS _]; apply/set0Pn; exists q.
have le_RM : #|S (inord i.+1)| + k <= M by apply: IH RN0; rewrite inordK ?ltnS // addSnnS.
have := peel (@cay_no_core n M.*2 M (leqnn _)) Sn0 (leq_trans (leq_addr _ _) le_RM) hP.
by rewrite addnS => lt_PR; apply: leq_trans le_RM; rewrite ltn_add2r.
Qed.

Lemma no_free_core : 0 < #|H| -> False.
Proof.
move=> H_ne; have := S_bound (i := ord0) (add0n M) (S0 H_ne).
rewrite -[X in _ <= X]add0n leq_add2r leqn0 cards_eq0.
by apply/negP; exact: S0.
Qed.

End NoFreeCore.

Lemma F_not_eulerian_avoidable : ~ eulerian_avoidable F.
Proof.
case=> d /(_ 2 (host (d 2).+1) (host_balanced (ltn0Sn _)) (host_nonempty _)).
case=> [v|H [H_ne [f [f_inj f_hom]] H_deg H_free]].
  exact: leq_trans (leqnSn _) (host_outdeg (ltn0Sn _) v).
exact: (no_free_core (ltn0Sn _) f_inj f_hom H_deg H_free H_ne).
Qed.

Lemma c4_orientations_not_eulerian_avoidable : ~ main.AX_c4_orientations_eulerian_avoidable.
Proof.
by move=> h; apply: F_not_eulerian_avoidable; apply: h; [exact: F_oriented | exact: F_c4].
Qed.
