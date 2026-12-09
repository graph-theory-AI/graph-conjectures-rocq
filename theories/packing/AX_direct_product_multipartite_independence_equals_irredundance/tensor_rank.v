(** * Tensor vectors of labels and their ranks

For [c : 'I_k.+3 -> rat] injective, a label [x] gets the tensor product of the vectors
[(1, c (x j))] over its coordinates, a row vector of dimension [2^(n+1)] whose coordinates are
indexed by the boolean functions on ['I_n.+1].  The dual vector of [y] is the tensor product of
the [(- c (y j), 1)], so that the product of the vector of [x] and the dual vector of [y] is
[\prod_j (c (x j) - c (y j))], nonzero iff [x] and [y] are adjacent.  The rank [rho c B] of a
family [B] is the dimension of the span of its vectors.

This file proves the rank of the dual vectors and that compressions do not increase the rank
([rho_compress]); the duality is used with the rank inequalities [rank_orth] and [rank_dual] of
GraphLib. *)

From GraphTheory Require Import digraph sgraph dom.
From GC.packing.AX_direct_product_multipartite_independence_equals_irredundance
  Require Import labelling compression.
From mathcomp Require Import boot perm algebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.

(** A product of row vectors [u *m w^T] (a 1 x 1 matrix) vanishes if its entry does. *)
Lemma dot0 d (u w : 'rV[rat]_d) : (u *m w^T) 0 0 = 0 -> u *m w^T = 0.
Proof. by move=> h; rewrite [LHS]mx11_scalar h raddf0. Qed.

(** ** Tensor vectors *)

Section Tensor.
Variables n k : nat.
Local Abbreviation d := #|{ffun 'I_n.+1 -> bool}|.
(** The tensor coordinate [m], as a boolean function on the coordinates of labels. *)
Local Abbreviation ev m := (enum_val m : {ffun 'I_n.+1 -> bool}).
Implicit Types (c : 'I_k.+3 -> rat) (x y : label n k) (B : {set label n k}).

(** The tensor vector of [x]; the tensor coordinate [m] is the set of [j] with [ev m j]. *)
Definition z c x : 'rV[rat]_d := \row_m \prod_j (if ev m j then c (x j) else 1).

(** The dual vector of [y]. *)
Definition zh c y : 'rV[rat]_d := \row_m \prod_j (if ev m j then 1 else - c (y j)).

(** The span of the vectors of a family of labels, and its rank. *)
Definition zspan c B := (\sum_(x in B) <<z c x>>)%MS.
Definition rho c B := \rank (zspan c B).

Lemma dot_z_zh c x y : (z c x *m (zh c y)^T) 0 0 = \prod_j (c (x j) - c (y j)).
Proof.
transitivity (\prod_j \sum_(b : bool) (if b then c (x j) else - c (y j))); last first.
  by apply: eq_bigr => j _; rewrite big_bool.
rewrite bigA_distr_bigA mxE (reindex enum_rank) /=.
  by apply: onW_bij; exists enum_val; [apply: enum_rankK | apply: enum_valK].
apply: eq_bigr => f _; rewrite !mxE enum_rankK -big_split.
by apply: eq_bigr => j _ /=; case: (f j); rewrite ?mulr1 ?mul1r.
Qed.

Lemma dot_neq0 c : injective c ->
  forall x y, ((z c x *m (zh c y)^T) 0 0 != 0) = adjQ x y.
Proof.
move=> ci x y; rewrite dot_z_zh /adjQ; apply/prodf_neq0/forallP => [h j|h j _].
  by move: (h j isT); rewrite subr_eq0 (inj_eq ci).
by rewrite subr_eq0 (inj_eq ci) h.
Qed.

Lemma rho_set0 c : rho c set0 = 0%N.
Proof. by rewrite /rho /zspan big_set0 mxrank0. Qed.

Lemma sub_zspan c B x : x \in B -> (z c x <= zspan c B)%MS.
Proof. by move=> xB; rewrite (sumsmx_sup x) // genmxE. Qed.

(** The dual vectors are, up to a permutation of the coordinates, the vectors for [- c]. *)
Lemma rank_zh c B : \rank (\sum_(y in B) <<zh c y>>)%MS = rho (fun a => - c a) B.
Proof.
pose f (m : 'I_d) := enum_rank [ffun j => ~~ ev m j].
have fK : involutive f.
  move=> m; apply: enum_val_inj; rewrite !enum_rankK.
  by apply/ffunP => j; rewrite !ffunE negbK.
pose P : 'M[rat]_d := perm_mx (perm (inv_inj fK))^-1.
have zhE y : zh c y = z (fun a => - c a) y *m P.
  rewrite /P -col_permE; apply/rowP => m; rewrite !mxE permE /f enum_rankK.
  by apply: eq_bigr => j _; rewrite ffunE; case: (ev m j).
have Pfree : row_free P by rewrite row_free_unit unitmx_perm.
rewrite /rho -(mxrankMfree (zspan _ B) Pfree); apply/eqmx_rank/eqmxP/eqmx_sym.
apply: eqmx_trans (sumsmxMr_gen _ _ _) _; apply: eqmx_sums => y _.
by rewrite zhE (eq_genmx (eqmxMr P (genmxE _))).
Qed.

(** ** Compressions do not increase the rank *)

Section CompressionRank.
Variables (c : 'I_k.+3 -> rat) (i : 'I_n.+1).
Hypotheses (c_inj : injective c) (c0 : c ord0 = 0).

(** Projection killing the tensor coordinates containing [i]. *)
Let pi : 'M[rat]_d := diag_mx (\row_m (if ev m i then 0 else 1)).

(** The part of [z c x] on the tensor coordinates containing [i], without the factor
[c (x i)]. *)
Let e x : 'rV[rat]_d := \row_m (if ev m i then
  \prod_(j | j != i) (if ev m j then c (x j) else 1) else 0).

Let z_pi x : z c x *m pi =
  \row_m (if ev m i then 0 else \prod_(j | j != i) (if ev m j then c (x j) else 1)).
Proof.
apply/rowP => m; rewrite mul_mx_diag !mxE (bigD1 i) //=.
by case: (ev m i); rewrite ?mulr0 ?mulr1 ?mul1r.
Qed.

Let z_pi_upd x a : z c (upd x i a) *m pi = z c x *m pi.
Proof.
rewrite !z_pi; apply/rowP => m; rewrite !mxE; case: ifP => // _.
by apply: eq_bigr => j /negPf ji; rewrite updE ji.
Qed.

Let e_upd x a : e (upd x i a) = e x.
Proof.
apply/rowP => m; rewrite !mxE; case: ifP => // _.
by apply: eq_bigr => j /negPf ji; rewrite updE ji.
Qed.

Let z_dec x : z c x = z c x *m pi + c (x i) *: e x.
Proof.
rewrite z_pi; apply/rowP => m; rewrite !mxE (bigD1 i) //=.
by case: (ev m i); rewrite ?mul1r ?add0r ?mulr0 ?addr0.
Qed.

Let e_pi x : e x *m pi = 0.
Proof.
by apply/rowP => m; rewrite mul_mx_diag !mxE; case: (ev m i); rewrite ?mulr0 ?mul0r.
Qed.

Theorem rho_compress B : (rho c (compress i B) <= rho c B)%N.
Proof.
set T := (\sum_(x in B) <<z c x *m pi>>)%MS.
set E := (\sum_(x in B | (1 < #|fib B i x|)%N) <<e x>>)%MS.
have sCTE : (zspan c (compress i B) <= T + E)%MS.
  apply/sumsmx_subP => y; rewrite inE genmxE => yC.
  have [a] : exists a, a \in fib B i y by apply/set0Pn; rewrite -card_gt0 (leq_ltn_trans _ yC).
  rewrite inE => yaB; rewrite (z_dec y) addmx_sub_adds //.
    by rewrite -(z_pi_upd y a) (sumsmx_sup (upd y i a)) // genmxE.
  have [y0|y0] := eqVneq (y i : nat) 0%N.
    by rewrite (_ : y i = ord0) ?c0 ?scale0r ?sub0mx //; apply: val_inj.
  apply/scalemx_sub; rewrite -(e_upd y a) (sumsmx_sup (upd y i a)) ?genmxE //.
  by rewrite yaB fib_upd (leq_ltn_trans _ yC) // lt0n.
apply: (leq_trans (mxrankS sCTE)); apply: leq_trans (mxrank_adds_leqif T E).1 _.
rewrite /rho -(mxrank_mul_ker (zspan c B) pi) leq_add // mxrankS //.
  by apply/sumsmx_subP => x xB; rewrite genmxE submxMr // sub_zspan.
apply/sumsmx_subP => x /andP[xB /card_gt1P[a [b [aF bF ab]]]].
rewrite genmxE sub_capmx; apply/andP; split; last exact/sub_kermxP/e_pi.
have eab : (c a - c b) *: e x = z c (upd x i a) - z c (upd x i b).
  rewrite [z c (upd x i a)]z_dec [z c (upd x i b)]z_dec !z_pi_upd !e_upd !updE eqxx.
  by rewrite opprD addrACA subrr add0r -scalerBl.
have cab : c a - c b != 0 by rewrite subr_eq0 (inj_eq c_inj).
rewrite -(scale1r (e x)) -(mulVf cab) -scalerA eab scalemx_sub // addmx_sub //.
  by apply: sub_zspan; rewrite inE in aF.
by rewrite eqmx_opp; apply: sub_zspan; rewrite inE in bF.
Qed.

End CompressionRank.

End Tensor.
