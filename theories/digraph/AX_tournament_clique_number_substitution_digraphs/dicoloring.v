(** * Dicolourings and back-triangle-free orders

Two facts on dicolourings ([dicoloring], colourings without monochromatic directed cycle): no
directed triangle is monochromatic, and if a digraph has no dicolouring with [k] colours, then
each dicolouring with [k + 1] colours uses all colours.  A vertex order in which no three
vertices are pairwise joined by backward arcs gives clique number at most 2. *)

From GraphTheory Require Import sgraph digraph.
From mathcomp Require Import boot.
From GC.GraphLib Require Import digraph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Dicolourings *)

Section Dicoloring.
Variable D : diGraph.

(** No directed triangle is monochromatic. *)
Lemma dicoloring_triangle T (col : D -> T) a b c :
  dicoloring col -> a -- b -> b -- c -> c -- a -> col a = col b -> col b = col c -> False.
Proof.
move=> [phi inc] ab bc ca eab ebc; have := ltn_trans (inc _ _ ab eab) (inc _ _ bc ebc).
by rewrite ltnNge ltnW // inc // eab ebc.
Qed.

(** If [D] has no dicolouring with [k] colours, then each dicolouring with [k + 1] colours uses
    all colours. *)
Lemma dicoloring_onto k (col : D -> 'I_k.+1) :
  ~ dicolorable D k -> dicoloring col -> forall c, exists y, col y = c.
Proof.
move=> ncol dcol c; have [y /eqP|none] := pickP [pred y | col y == c]; first by exists y.
have neq y : c != col y by rewrite eq_sym; apply/negbT/none.
case: ncol; apply/dicolorableP; exists (fun y => sval (unlift_some (neq y))).
apply: dicoloring_merge dcol => x y.
by case: (unlift_some (neq x)) => i /= -> _; case: (unlift_some (neq y)) => j /= -> _ ->.
Qed.

(** ** Orders without back triangles *)

(** [u] and [v] are joined by an arc that goes backward in the order given by [f]. *)
Definition back (f : D -> nat) (u v : D) : bool :=
  (f u < f v) && (v -- u) || (f v < f u) && (u -- v).

Lemma back_sym f u v : back f u v = back f v u.
Proof. by rewrite /back orbC. Qed.

(** No three vertices are pairwise joined by backward arcs. *)
Definition back_triangle_free (f : D -> nat) : Prop :=
  forall a b c, back f a b -> back f b c -> back f a c -> False.

Lemma diclique_number_le2 f :
  injective f -> back_triangle_free f -> diclique_number D <= 2.
Proof.
move=> f_inj free; apply/diclique_number_leP; exists f; split=> // K backK.
rewrite leqNgt; apply/negP => /card_gt2P[a [b [c [[aK bK cK] [ab bc ca]]]]].
have bk x y : x \in K -> y \in K -> x != y -> back f x y.
  move=> xK yK; rewrite -(inj_eq f_inj) neq_ltn /back => /orP[] lt.
    by rewrite lt (backK _ _ xK yK lt).
  by rewrite lt (backK _ _ yK xK lt) orbT.
by apply: (free a b c); apply: bk; rewrite // eq_sym.
Qed.

End Dicoloring.

(** ** Lexicographic numberings *)

Lemma lex_ltE M a b c d :
  b < M -> d < M -> (a * M + b < c * M + d) = (a < c) || (a == c) && (b < d).
Proof.
have lt x y z t : y < M -> x < z -> x * M + y < z * M + t.
  move=> yM xz; apply: ltn_addr; apply: leq_trans (_ : x.+1 * M <= _).
    by rewrite mulSnr ltn_add2l.
  by rewrite leq_mul2r xz orbT.
move=> bM dM; case: (ltngtP a c) => [ac|ca|->]; [exact: lt | | by rewrite ltn_add2l].
by apply/negbTE; rewrite -leqNgt ltnW // lt.
Qed.

Lemma lex_inj M a b c d : b < M -> d < M -> a * M + b = c * M + d -> a = c /\ b = d.
Proof.
move=> bM dM eq_ab; have M_gt0 : 0 < M by apply: leq_ltn_trans bM.
have /(congr1 (divn^~ M)) := eq_ab; have /(congr1 (modn^~ M)) := eq_ab.
by rewrite !modnMDl !divnMDl // !modn_small // !divn_small // !addn0.
Qed.
