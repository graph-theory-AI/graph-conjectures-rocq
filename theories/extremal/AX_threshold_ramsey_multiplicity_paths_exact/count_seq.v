(** * Sequences: alternating sequences, patterns and counting

General facts on sequences used to count paths in [count.v]:
- a sequence that is not sorted has two consecutive unrelated elements ([not_sorted_split]);
- in a sequence alternating between [P] and its complement, there is at most one more element
  of [P] than of its complement, and if there is exactly one more, the pattern is
  [P, ~P, P, ..., ~P, P] ([alt_count_le], [alt_count_eq]);
- a sequence is determined by its pattern [map g s] and by its subsequences of elements with a
  given value of [g] ([map_filter_inj]);
- counting: a duplicate-free sequence in [A] has at most [#|A|] elements ([uniq_size_le]), and
  the interval [[a, b)] of ['I_n] has [b - a] elements ([card_ord_range]);
- small facts on arithmetic, ordinals and filters. *)

From GraphTheory Require Import preliminaries.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Seqs.
Variable T : eqType.
Implicit Types s : seq T.

Lemma not_sorted_split (e : rel T) s :
  ~~ sorted e s -> exists s1 a b s2, s = s1 ++ [:: a, b & s2] /\ ~~ e a b.
Proof.
elim: s => [|x [|y s] IH] //=; case exy: (e x y) => /=.
  by case/IH => s1 [a [b [s2 [-> ab]]]]; exists (x :: s1), a, b, s2.
by move=> _; exists [::], x, y, s; rewrite exy.
Qed.

Lemma sorted_and (e e' : rel T) s :
  sorted e s -> sorted e' s -> sorted [rel x y | e x y && e' x y] s.
Proof. by case: s => //= x s; rewrite path_relI => -> ->. Qed.

Section Alternating.
Variable P : pred T.

(** Consecutive elements, one in [P] and one not. *)
Definition alt_rel : rel T := fun x y => P x != P y.

Lemma alt_path_count_le x s :
  path alt_rel x s -> count P (x :: s) <= count (predC P) (x :: s) + P x.
Proof.
elim: s x => [|y s IH] x /=; first by case: (P x).
case/andP=> pxy /IH /=; move: pxy; rewrite /alt_rel; case: (P x) (P y) => [] [] //= _.
all: by rewrite !(add0n, addn0, add1n, addn1) ?ltnS.
Qed.

Lemma alt_count_le s : sorted alt_rel s -> count P s <= count (predC P) s + 1.
Proof.
by case: s => //= x s /alt_path_count_le /leq_trans; apply; rewrite leq_add2l leq_b1.
Qed.

(** The pattern [P, ~P, ..., P] with [k] elements outside [P]. *)
Definition alt_pattern (k : nat) : seq bool := flatten (nseq k [:: true; false]) ++ [:: true].

Lemma alt_patternE k : alt_pattern k = true :: flatten (nseq k [:: false; true]).
Proof. by elim: k => //= k; rewrite /alt_pattern /= => ->. Qed.

Lemma alt_count_eq s : sorted alt_rel s -> count P s = (count (predC P) s).+1 ->
  map P s = alt_pattern (count (predC P) s).
Proof.
elim: {s}(size s) {-2}s (leqnn (size s)) => [|n IH] [|x [|y s]] //=.
  by move=> _ _; case: (P x).
rewrite ltnS => sn /[dup] pxy /andP[pxyE pys] ce.
have := @alt_path_count_le x (y :: s) pxy; rewrite /= ce -addn1 leq_add2l lt0b => Px.
have Py : P y = false by move: pxyE; rewrite /alt_rel Px; case: (P y).
move: ce; rewrite Px Py /= !add1n !add0n => -[ce].
by rewrite (IH s (ltnW sn) (path_sorted pys) ce).
Qed.

End Alternating.

(** A sequence is determined by the values [map g s] and the subsequences of its elements with
    each value of [g]. *)
Lemma map_filter_inj (C : eqType) (g : T -> C) s s' : map g s = map g s' ->
  (forall c, filter (preim g (pred1 c)) s = filter (preim g (pred1 c)) s') -> s = s'.
Proof.
elim: s s' => [|x s IH] [|x' s'] //= [gx ms] hf; have := hf (g x); rewrite /= eqxx gx eqxx.
case=> <- _; congr cons; apply: IH => // c; have := hf c; rewrite /= gx.
by case: eqP => // _ [].
Qed.

End Seqs.

Lemma uniq_size_le (T : finType) (A : pred T) (s : seq T) : uniq s -> all A s -> size s <= #|A|.
Proof.
move=> us /allP sA; rewrite -(card_uniqP us); apply: subset_leq_card.
by apply/subsetP => x /sA.
Qed.

Lemma card_ord_range (n a b : nat) :
  a <= b -> b <= n -> #|[pred i : 'I_n | a <= i < b]| = b - a.
Proof.
move=> ab bn; rewrite cardE -(size_map val) /enum_mem -enumT /=.
rewrite (@eq_filter _ _ (preim val (fun i => a <= i < b))) // -filter_map val_enum_ord.
have -> : iota 0 n = iota 0 a ++ iota a (b - a) ++ iota b (n - b).
  by rewrite catA -iotaD subnKC // -iotaD subnKC.
rewrite size_filter !count_cat (@eq_in_count _ _ pred0 (iota 0 a)).
  by move=> i; rewrite mem_iota /= ltnNge => /negPf ->.
rewrite (@eq_in_count _ _ predT (iota a _)); try by move=> i; rewrite mem_iota subnKC // => /andP[].
rewrite (@eq_in_count _ _ pred0 (iota b _)) ?count_pred0 ?count_predT ?size_iota ?addn0 //.
by move=> i; rewrite mem_iota => /andP[bi _] /=; rewrite ltnNge bi andbF.
Qed.

(** Two inequalities whose sum is an equality are equalities. *)
Lemma add_tight (x1 y1 x2 y2 : nat) :
  x1 <= y1 -> x2 <= y2 -> y1 + y2 <= x1 + x2 -> x1 = y1 /\ x2 = y2.
Proof.
move=> h1 h2 h; have e : x1 + x2 = y1 + y2 by apply/anti_leq; rewrite leq_add.
split; apply/anti_leq; rewrite ?h1 ?h2 //=.
  by rewrite -(leq_add2r x2) e leq_add2l.
by rewrite -(leq_add2l x1) e leq_add2r.
Qed.

(** Two distinct elements [a], [b] of ['I_n] smaller than [2] are all of them. *)
Lemma lt2_cases (n : nat) (x a b : 'I_n) :
  x < 2 -> a < 2 -> b < 2 -> a != b -> (x == a) || (x == b).
Proof. by rewrite -!val_eqE; case: x a b => [[|[|x]] ?] [[|[|a]] ?] [[|[|b]] ?]. Qed.

Lemma filter_hasN (T : eqType) (P : pred T) (s : seq T) : ~~ has P s -> filter P s = [::].
Proof. by rewrite has_filter negbK => /eqP. Qed.

Lemma hasN_take_drop (T : eqType) (P : pred T) (p : nat) (s : seq T) :
  ~~ has P s -> ~~ has P (take p s) && ~~ has P (drop p s).
Proof. by rewrite -[in X in X -> _](cat_take_drop p s) has_cat negb_or. Qed.
