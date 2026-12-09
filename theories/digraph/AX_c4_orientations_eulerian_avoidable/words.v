(** * A Cayley graph without small 2-cores

Let [W] be the set of words of length at most [g] over the alphabet ['I_n].  For a letter [j],
the involution [tog j] of [W] appends [j] to a reduced word (no two consecutive equal letters)
if it does not end with [j] and has length less than [g], removes it if the word ends with [j],
and fixes the other words.  Its permutation [sigma j] generates, by right multiplication, the
relation [e] on the group [{perm W}]: [e p q] when [q = p * sigma j] for some [j].

The relation [e] has no small 2-core: there are no sets [P0] (nonempty) and [R0] (of size at most
[M] with [2 M <= g]) such that every element of [P0] has two [e]-neighbours in [R0] and
conversely.  Indeed, fix [r0] in [R0] and let [psi p] be the image by [p] of [r0^-1] applied to
the empty word.  Then [psi r0] is empty and [psi (p * sigma j) = tog j (psi p)].  Starting from
[r0] and alternating between [R0] and [P0], one of the two neighbours of the current element
lengthens the reduced word [psi], since at most one of them shortens it.  This gives elements of
[R0] whose words have lengths [0, 2, ..., 2 M], hence [M + 1] elements. *)

From mathcomp Require Import boot finite_group.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GroupScope.

Section Words.
Variables (n g : nat).

(** Words are stored with their last letter first. *)
Abbreviation word := (g.-bseq 'I_n).

(** A word is reduced if it has no two consecutive equal letters. *)
Definition reduced (w : seq 'I_n) : bool := sorted (fun a b => a != b) w.

Lemma reduced_cons a w : reduced (a :: w) = (ohead w != Some a) && reduced w.
Proof. by case: w => //= b w; rewrite eq_sym. Qed.

(** Toggling the last letter [j]; words that are not reduced are fixed, so that [tog j] is an
    involution of the whole type of words. *)
Definition tog_seq (j : 'I_n) (w : seq 'I_n) : seq 'I_n :=
  if ~~ reduced w then w else
  if ohead w == Some j then behead w else
  if size w < g then j :: w else w.

Lemma size_tog j (w : word) : size (tog_seq j w) <= g.
Proof.
rewrite /tog_seq; case: ifP => _; first exact: size_bseq.
case: ifP => _; last by case: ifP => // _; exact: size_bseq.
by rewrite size_behead (leq_trans (leq_pred _) (size_bseq w)).
Qed.

Definition tog j (w : word) : word := Bseq (size_tog j w).

Lemma tog_grow j w :
  reduced w -> size w < g -> ohead w != Some j -> tog_seq j w = j :: w.
Proof. by move=> rw lt_wg hj; rewrite /tog_seq rw (negbTE hj) lt_wg. Qed.

Lemma togK j : involutive (tog j).
Proof.
case=> w sw; apply: val_inj => /=.
have [rw|nrw] := boolP (reduced w); last by rewrite /tog_seq (negbTE nrw) /= (negbTE nrw).
case: (eqVneq (ohead w) (Some j)) => [|hj].
  case: w sw rw => [|a w] // sw; rewrite reduced_cons => /andP[ha rw] [<-].
  by rewrite {2}/tog_seq reduced_cons ha rw /= eqxx tog_grow.
have [lt_wg|le_gw] := ltnP (size w) g.
  by rewrite (tog_grow rw lt_wg hj) /tog_seq reduced_cons hj rw /= eqxx.
have tw : tog_seq j w = w by rewrite /tog_seq rw (negbTE hj) ltnNge le_gw.
by rewrite !tw.
Qed.

(** The generators of the group [{perm word}] (it is not necessary to consider the subgroup that
    they generate). *)
Definition sigma (j : 'I_n) : {perm word} := perm (can_inj (togK j)).

Lemma sigma_inj : 0 < g -> injective sigma.
Proof.
move=> g0 a b /(congr1 (fun s : {perm word} => val (s [bseq]))).
by rewrite !permE /= /tog_seq /= g0 => -[].
Qed.

Lemma mul_sigmaK p j : p * sigma j * sigma j = p.
Proof. by apply/permP => w; rewrite !permM !permE togK. Qed.

(** The relation of the Cayley graph. *)
Definition e (p q : {perm word}) : bool := [exists j, q == p * sigma j].

Lemma e_sym : symmetric e.
Proof.
suff h p q : e p q -> e q p by move=> p q; apply/idP/idP => /h.
by case/existsP=> j /eqP ->; apply/existsP; exists j; rewrite mul_sigmaK.
Qed.

Lemma card_perm_word : 0 < g -> n <= #|{perm word}|.
Proof. by move=> g0; have := @leq_card _ _ sigma (sigma_inj g0); rewrite card_ord. Qed.

(** ** No small 2-core *)

Variable M : nat.
Hypothesis le_Mg : M.*2 <= g.

Lemma cay_no_core (P0 R0 : {set {perm word}}) :
  P0 != set0 -> #|R0| <= M ->
  {in P0, forall p, 1 < #|[set q in R0 | e p q]|} ->
  {in R0, forall r, 1 < #|[set q in P0 | e q r]|} -> False.
Proof.
move=> /set0Pn[p0 p0P] le_R0 hP hR.
have [r0 r0R] : exists r0, r0 \in R0.
  by have /card_gt0P[r] := ltnW (hP _ p0P); rewrite inE => /andP[rR _]; exists r.
pose psi (p : {perm word}) := p (r0^-1 [bseq]).
have psiM p j : psi (p * sigma j) = tog j (psi p) by rewrite /psi permM permE.
pose side t := if odd t then P0 else R0.
have nb t p : p \in side t -> 1 < #|[set q in side t.+1 | e p q]|.
  rewrite /side /=; case: (odd t) => /=; first exact: hP.
  move/hR; rewrite (_ : [set q in P0 | e q p] = [set q in P0 | e p q]) //.
  by apply/setP => q; rewrite !inE e_sym.
have claim t : t <= g -> exists2 p, p \in side t & reduced (psi p) && (size (psi p) == t).
  elim: t => [_|t IH lt_tg]; first by exists r0 => //; rewrite /psi permKV.
  have [p pS /andP[rp /eqP sp]] := IH (ltnW lt_tg).
  have /card_gt1P[q1 [q2 [+ + q12]]] := nb t p pS.
  rewrite !inE => /andP[q1S /existsP[a /eqP q1E]] /andP[q2S /existsP[b /eqP q2E]].
  have [c [qcS hc]] : exists c, [/\ p * sigma c \in side t.+1 & ohead (psi p) != Some c].
    case: (eqVneq (ohead (psi p)) (Some a)) => [ha|ha]; last by exists a; rewrite -q1E.
    exists b; rewrite -q2E q2S ha; split=> //; apply: contraNneq q12 => -[ab].
    by rewrite q1E q2E ab.
  exists (p * sigma c) => //.
  have lt_pg : size (psi p) < g by rewrite sp.
  by rewrite psiM /= tog_grow // reduced_cons hc rp /= sp eqxx.
pose h p := inord (size (psi p))./2 : 'I_M.+1.
have sub : [set: 'I_M.+1] \subset h @: R0.
  apply/subsetP => m _.
  have /claim[p pR /andP[_ /eqP sp]] : m.*2 <= g.
    by rewrite (leq_trans _ le_Mg) // leq_double -ltnS.
  apply/imsetP; exists p; first by move: pR; rewrite /side odd_double.
  by rewrite /h /= sp doubleK inord_val.
have := leq_trans (subset_leq_card sub) (leq_imset_card h R0).
by rewrite cardsT card_ord ltnNge le_R0.
Qed.

End Words.

Arguments sigma {n g} j.
