(** * The host digraphs

For [n > 0], let [M = n * n] and let [G] be the group [{perm W}] of [words.v] for words of
length at most [2 M] over ['I_n].  The digraph [host n] has a bottleneck [B = 'I_n] and [M + 1]
layers, copies of [G]:
- every vertex of [B] points to every vertex of the first layer;
- the vertex [p] of the layer [i] points to the vertices [p * sigma j] of the layer [i + 1];
- every vertex of the last layer points to every vertex of [B].
It is Eulerian (balanced), of minimum out-degree [n]: the vertices of [B] have in- and
out-degree [#|G| >= n], the other ones have in- and out-degree [n].  The in-degrees are obtained
from the out-degrees through the arc-reversing involution that reverses the order of the
layers. *)

From GraphTheory Require Import preliminaries digraph.
From GC.digraph.AX_c4_orientations_eulerian_avoidable Require main.
From GC.digraph.AX_c4_orientations_eulerian_avoidable Require Import words.
From mathcomp Require Import boot finite_group.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GroupScope.

Abbreviation outdeg := main.outdeg.
Abbreviation indeg := main.indeg.
Abbreviation min_outdeg_ge := main.min_outdeg_ge.
Abbreviation balanced_digraph := main.balanced_digraph.

Section Host.
Variable n : nat.
Abbreviation M := (n * n)%N.
Abbreviation G := {perm (M.*2).-bseq 'I_n}.

(** [inl b] is the vertex [b] of [B], [inr (i, p)] is the vertex [p] of the layer [i]. *)
Definition harc (x y : 'I_n + 'I_M.+1 * G) : bool :=
  match x, y with
  | inl _, inr (i, _) => i == ord0
  | inr (i, p), inr (i', q) => (i.+1 == i') && e p q
  | inr (i, _), inl _ => i == ord_max
  | _, _ => false
  end.

Definition host : diGraph := DiGraph harc.

Lemma hostE (x y : host) : x -- y = harc x y.
Proof. by []. Qed.

(** The out-neighbour of [inr (i, p)] given by the letter [j]. *)
Definition succ (i : 'I_M.+1) (p : G) (j : 'I_n) : host :=
  if i < M then inr (inord i.+1, p * sigma j) else inl j.

Lemma out_inl b : N(inl b : host) = [set (inr (ord0, p) : host) | p : G].
Proof.
apply/setP => -[b'|[i p]]; rewrite !inE hostE /=.
  by apply/esym/imsetP => -[].
apply/eqP/imsetP => [->|[q _ [-> _]] //]; by exists p.
Qed.

Lemma ord_maxE m (i : 'I_m.+1) : (i == ord_max) = ~~ (i < m).
Proof. by rewrite -leqNgt -val_eqE eqn_leq -ltnS ltn_ord. Qed.

Lemma out_inr i p : N(inr (i, p) : host) = [set succ i p j | j : 'I_n].
Proof.
apply/setP => y; rewrite inE hostE /succ; case: ltnP => [iM|Mi].
  case: y => [b|[i' q]] /=; first by rewrite ord_maxE iM; apply/esym/imsetP => -[].
  apply/andP/imsetP => [[/eqP ii' /existsP[j /eqP ->]]|[j _ [-> ->]]].
    by exists j => //; congr (inr (_, _)); apply/val_inj; rewrite /= inordK // -ii'.
  by rewrite inordK // eqxx; split=> //; apply/existsP; exists j.
case: y => [b|[i' q]] /=; first by rewrite ord_maxE -leqNgt Mi; apply/esym/imsetP; exists b.
by rewrite gtn_eqF ?(leq_trans (ltn_ord i')) //; apply/esym/imsetP => -[].
Qed.

(** Arcs out of [B] go to the first layer, the other ones are given by [succ]. *)
Lemma arc_inl b (y : host) : (inl b : host) -- y -> exists p, y = inr (ord0, p).
Proof. by case: y => // -[i p] /eqP ->; exists p. Qed.

Lemma arc_inr i p (y : host) : (inr (i, p) : host) -- y -> exists j, y = succ i p j.
Proof.
move=> py; have : y \in N(inr (i, p) : host) by rewrite inE.
by rewrite out_inr => /imsetP[j _ ->]; exists j.
Qed.

Lemma host_loopless (x : host) : ~~ x -- x.
Proof. by rewrite hostE; case: x => // -[i p] /=; rewrite gtn_eqF. Qed.

Hypothesis n_gt0 : 0 < n.

Lemma g_gt0 : 0 < M.*2.
Proof. by rewrite double_gt0 muln_gt0 n_gt0. Qed.

Lemma succ_inj i p : injective (succ i p).
Proof.
by rewrite /succ => j j'; case: ifP => _ [] // /mulgI /(sigma_inj g_gt0).
Qed.

Lemma outdeg_host (x : host) : outdeg x = if x is inl _ then #|G| else n.
Proof.
rewrite /main.outdeg; case: x => [b|[i p]]; first by rewrite out_inl card_imset // => p q [].
by rewrite out_inr card_imset ?card_ord //; exact: succ_inj.
Qed.

(** The involution reversing the order of the layers reverses the arcs. *)
Definition flip (x : host) : host := if x is inr (i, p) then inr (rev_ord i, p) else x.

Lemma flipK : involutive flip.
Proof. by case=> // -[i p]; rewrite /= rev_ordK. Qed.

Lemma arc_flip (x y : host) : x -- y = flip y -- flip x.
Proof.
have r0 : rev_ord ord0 = ord_max :> 'I_M.+1 by exact/val_inj/subn1.
rewrite !hostE; case: x y => [b|[i p]] [b'|[i' q]] //=.
- by rewrite -r0 (inj_eq rev_ord_inj).
- by rewrite -r0 -(inj_eq rev_ord_inj) rev_ordK.
by rewrite e_sym subnSK // eqn_sub2lE ?(ltnW (ltn_ord _)) // eq_sym.
Qed.

Lemma indeg_host (x : host) : indeg x = outdeg x.
Proof.
rewrite /main.indeg; have -> : [set u | u -- x] = flip @^-1: N(flip x).
  by apply/setP => u; rewrite !inE [u -- x]arc_flip.
rewrite (card_preimset _ (can_inj flipK)) -/(main.outdeg _) !outdeg_host.
by case: x => // -[].
Qed.

Lemma host_balanced : balanced_digraph host.
Proof. by apply/forallP => x; rewrite indeg_host. Qed.

Lemma host_outdeg : min_outdeg_ge host n.
Proof. by move=> x; rewrite outdeg_host; case: x => // _; exact: card_perm_word g_gt0. Qed.

Lemma host_nonempty : 0 < #|host|.
Proof. by apply/card_gt0P; exists (inr (ord0, 1)). Qed.

End Host.
