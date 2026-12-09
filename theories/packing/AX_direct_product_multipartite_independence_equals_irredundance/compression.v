(** * Coordinate compression of families of labels

The compression of a family [B] of labels in the direction [i] replaces every fibre of [B]
(labels agreeing outside the coordinate [i]) by the initial segment of the same size.  It keeps
independence, does not decrease the weight when the part sizes are nonincreasing, and after
compressing once in every direction the family is a down-set for the coordinatewise order. *)

From GraphTheory Require Import digraph sgraph dom.
From GC.packing.AX_direct_product_multipartite_independence_equals_irredundance
  Require Import labelling.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Sums over initial segments *)

Section Rearrangement.
Variable t : nat -> nat.
Hypothesis t_mono : forall a b, a <= b -> t b <= t a.

Lemma sum_uniq_seq (l : seq nat) : uniq l -> \sum_(a <- l) t a <= \sum_(c < size l) t c.
Proof.
have [M lM] : exists M, all (fun a => a < M) l.
  exists (\max_(a <- l) a).+1; apply/allP => a al; rewrite ltnS.
  exact: (@leq_bigmax_seq _ l xpredT (fun a => a) a al isT).
elim: M l lM => [|M IH] l lM ul; first by case: l lM ul => [|a l] //= _ _; rewrite big_nil big_ord0.
have ltM a : a \in l -> a != M -> a < M.
  by move=> al aM; rewrite ltn_neqAle aM -ltnS (allP lM).
have [Ml|Ml] := boolP (M \in l); last first.
  by apply: (IH _ _ ul); apply/allP => a al; apply: ltM (al) _; apply: contraNneq Ml => <-.
have rM : all (fun a => a < M) (rem M l).
  by apply/allP => a; rewrite (mem_rem_uniq _ ul) inE => /andP[aM /ltM]; apply.
have sr : size (rem M l) <= M.
  rewrite -[X in _ <= X](size_iota 0); apply: uniq_leq_size (rem_uniq _ ul) _ => a ar.
  by rewrite mem_iota add0n (allP rM _ ar).
have sl : size l = (size (rem M l)).+1.
  by rewrite size_rem // prednK // lt0n size_eq0; apply: contraTneq Ml => ->.
rewrite (perm_big _ (perm_to_rem Ml)) big_cons sl big_ord_recr /= addnC.
by rewrite leq_add ?IH ?t_mono ?rem_uniq.
Qed.

(** A sum over a set of [m] values is at most the sum over the [m] first values. *)
Lemma sum_initial m (F : {set 'I_m}) : \sum_(a in F) t a <= \sum_(a : 'I_m | a < #|F|) t a.
Proof.
have uF : uniq [seq val a | a <- enum F] by rewrite (map_inj_uniq val_inj) enum_uniq.
have := sum_uniq_seq uF.
rewrite big_map big_enum size_map -cardE => /leq_trans; apply.
by rewrite (big_ord_widen m t) // (leq_trans (max_card _)) ?card_ord.
Qed.

End Rearrangement.

(** ** Compression *)

Section Compression.
Variables n k : nat.
Implicit Types (x y r : label n k) (B : {set label n k}) (i j : 'I_n.+1).

(** The fibre of [B] through [x] in the direction [i]: the values [a] with [upd x i a] in [B]. *)
Definition fib B i x := [set a | upd x i a \in B].

(** The compression of [B] in the direction [i]. *)
Definition compress i B := [set x : label n k | x i < #|fib B i x|].

Lemma fib_upd B i x a : fib B i (upd x i a) = fib B i x.
Proof. by apply/setP => b; rewrite !inE upd_upd. Qed.

Lemma mem_fib B i x : (x i \in fib B i x) = (x \in B).
Proof. by rewrite inE upd_id. Qed.

Lemma fib_compress B i x : fib (compress i B) i x = [set a : 'I_k.+3 | a < #|fib B i x|].
Proof. by apply/setP => a; rewrite !inE fib_upd updE eqxx. Qed.

Lemma compress_nonempty B i x : x \in B -> upd x i ord0 \in compress i B.
Proof.
by move=> xB; rewrite inE fib_upd updE eqxx card_gt0; apply/set0Pn; exists (x i); rewrite mem_fib.
Qed.

Lemma indep_compress B i : indep B -> indep (compress i B).
Proof.
move=> /indepP indB; apply/indepP => x y; rewrite !inE => xF yF; apply/negP => xy.
have key a b : a \in fib B i x -> b \in fib B i y -> a = b.
  rewrite !inE => xa yb; apply/eqP; apply: contraTT (indB _ _ xa yb) => ab; rewrite negbK.
  by apply/forallP => j; rewrite !updE; case: (j == i) => //; apply: (forallP xy).
have [a xa] : exists a, a \in fib B i x by apply/set0Pn; rewrite -card_gt0 (leq_ltn_trans _ xF).
have [b yb] : exists b, b \in fib B i y by apply/set0Pn; rewrite -card_gt0 (leq_ltn_trans _ yF).
have x1 : #|fib B i x| <= 1.
  by rewrite -(cards1 b); apply/subset_leq_card/subsetP => a' /key /(_ yb) ->; rewrite set11.
have y1 : #|fib B i y| <= 1.
  by rewrite -(cards1 a); apply/subset_leq_card/subsetP => b' /(key _ _ xa) ->; rewrite set11.
move: (leq_trans xF x1) (leq_trans yF y1) (forallP xy i); rewrite !ltnS !leqn0 => /eqP x0 /eqP y0.
by rewrite (_ : x i = y i) ?eqxx //; apply: val_inj; rewrite /= x0 y0.
Qed.

(** ** Weights *)

Variable s : 'I_n.+1 -> nat -> nat.
Hypothesis s_mono : forall j a b, a <= b -> s j b <= s j a.
Local Abbreviation W := (weight_set (wlab s)).

Lemma sum_fib B i (F : label n k -> nat) :
  \sum_(x in B) F x = \sum_(r : label n k | r i == ord0) \sum_(a in fib B i r) F (upd r i a).
Proof.
rewrite (partition_big (fun x => upd x i ord0) (fun r => r i == ord0));
  first [by move=> x _; rewrite updE eqxx | idtac].
apply: eq_bigr => r /eqP r0; rewrite -(big_imset _ (in2W (@upd_inj _ _ r i))) /=.
apply: eq_bigl => x; apply/andP/imsetP => [[xB /eqP <-]|[a]].
  by exists (x i); rewrite ?inE upd_upd upd_id.
by rewrite inE => aB ->; rewrite upd_upd -r0 upd_id.
Qed.

Lemma W_fib B i : W B =
  \sum_(r : label n k | r i == ord0) (\prod_(j | j != i) s j (r j)) * \sum_(a in fib B i r) s i a.
Proof.
rewrite /weight_set (sum_fib _ i); apply: eq_bigr => r _; rewrite big_distrr /=.
apply: eq_bigr => a _; rewrite /wlab (bigD1 i) //= updE eqxx mulnC; congr (_ * _).
by apply: eq_bigr => j /negPf ji; rewrite updE ji.
Qed.

Lemma W_compress B i : W B <= W (compress i B).
Proof.
rewrite !(W_fib _ i); apply: leq_sum => r _; rewrite leq_mul2l fib_compress; apply/orP; right.
apply: (leq_trans (sum_initial (s_mono i) _)).
by apply/eq_leq/eq_bigl => a; rewrite inE.
Qed.

(** ** Down-sets *)

(** [B] is compressed in the direction [i]: closed under decreasing the coordinate [i]. *)
Definition compressed i B := forall x (a : 'I_k.+3), x \in B -> a <= x i -> upd x i a \in B.

Lemma compress_compressed i B : compressed i (compress i B).
Proof. by move=> x a; rewrite !inE fib_upd updE eqxx => xi ax; apply: leq_ltn_trans xi. Qed.

Lemma compressed_compress i j B : i != j -> compressed i B -> compressed i (compress j B).
Proof.
move=> ij cB x a; have ji : j != i by rewrite eq_sym.
rewrite !inE updE (negPf ji) => xj ax; apply: (leq_trans xj).
apply/subset_leq_card/subsetP => b; rewrite !inE => xb.
by rewrite upd_comm //; apply: cB xb _; rewrite updE (negPf ij).
Qed.

(** Compression in every direction, one after the other. *)
Definition compress_all B := foldr compress B (enum 'I_n.+1).

Lemma compress_all_ind (P : {set label n k} -> Prop) B :
  (forall i B, P B -> P (compress i B)) -> P B -> P (compress_all B).
Proof. by move=> PC PB; rewrite /compress_all; elim: (enum _) => //= i l IH; apply: PC. Qed.

Lemma compressed_all B i : compressed i (compress_all B).
Proof.
rewrite /compress_all; have : i \in enum 'I_n.+1 by rewrite mem_enum.
elim: (enum _) => // j l IH; rewrite inE /=.
case: (eqVneq i j) => [-> _|ij il]; first exact: compress_compressed.
exact: compressed_compress (IH il).
Qed.

Lemma down_closed B x y : (forall i, compressed i B) -> x \in B ->
  (forall j, y j <= x j) -> y \in B.
Proof.
move=> cB xB yx.
have H m : m <= n.+1 -> [ffun j : 'I_n.+1 => if j < m then y j else x j] \in B.
  elim: m => [_|m IH lt].
    by rewrite (_ : [ffun _ => _] = x) //; apply/ffunP => j; rewrite ffunE.
  have -> : [ffun j : 'I_n.+1 => if j < m.+1 then y j else x j] =
      upd [ffun j : 'I_n.+1 => if j < m then y j else x j] (Ordinal lt) (y (Ordinal lt)).
    apply/ffunP => j; rewrite !ffunE ltnS leq_eqVlt -val_eqE /=.
    by case: eqP => [jm|//]; rewrite (_ : j = Ordinal lt) //; apply: val_inj.
  by apply: cB; [exact: IH (ltnW lt) | rewrite ffunE ltnn yx].
rewrite (_ : y = [ffun j : 'I_n.+1 => if j < n.+1 then y j else x j]) ?H //.
by apply/ffunP => j; rewrite ffunE ltn_ord.
Qed.

End Compression.
