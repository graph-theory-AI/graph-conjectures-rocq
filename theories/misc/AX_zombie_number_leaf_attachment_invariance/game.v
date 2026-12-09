(** * Generic facts on the game of zombies and survivors

- [#|G|] zombies win on [G], with one zombie on each vertex ([zombies_win_card]).
- The zombie number exists, in the weak form [zombie_number_exists].
- Escape lemma ([escape_win]).  Let [ok c x s] be a family of conditions on a zombie at [x] and
  the survivor at [s], and [nx c s] a move of the survivor.  If [ok c x s] implies [x != s],
  and if a zombie step from [x] towards [s] leads to some [y != s] with [ok c y (nx c s)], then
  a survivor starting at [s0] with [ok c (Z0 i) s0] for every zombie [i] is never captured: it
  plays [nx c].  So if every placement of [k] zombies admits such [c] and [s0], then [k] zombies
  do not win. *)

From GraphTheory Require Import digraph sgraph.
From GC.misc.AX_zombie_number_leaf_attachment_invariance Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation graph_dist := main.graph_dist.
Abbreviation cop_position := main.cop_position.
Abbreviation captured := main.captured.
Abbreviation zombies_capture := main.zombies_capture.
Abbreviation zombies_win := main.zombies_win.
Abbreviation zombie_number := main.zombie_number.

Section Game.
Variable G : sgraph.

Lemma zombies_win_card : zombies_win G #|G|.
Proof.
exists 0; apply/existsP; exists [ffun i => enum_val i]; apply/forallP => s0.
by rewrite /= orbF; apply/existsP; exists (enum_rank s0); rewrite ffunE enum_rankK.
Qed.

(** The zombie number exists (intuitionistically, in this weak form). *)
Lemma zombie_number_exists : ~ (forall k, ~ zombie_number G k).
Proof.
move=> noz; suff nowin k : ~ zombies_win G k by apply: (nowin _ zombies_win_card).
by elim/ltn_ind: k => k IH w; apply: (noz k).
Qed.

Section Escape.
Variables (C : Type) (ok : C -> G -> G -> bool) (nx : C -> G -> G).
Hypothesis ok_neq : forall c x s, ok c x s -> x != s.
Hypothesis nx_dom : forall c s, s -*- nx c s.
Hypothesis ok_step : forall c x s y, ok c x s -> x -- y -> graph_dist y s < graph_dist x s ->
  (y != s) && ok c y (nx c s).

Lemma escape k c t (Z : cop_position G k) s :
  (forall i, ok c (Z i) s) -> ~~ zombies_capture t Z s.
Proof.
elim: t Z s => [|t IH] Z s okZ /=.
all: have /negbTE-> //= : ~~ captured Z s by apply/existsPn => i; apply: ok_neq (okZ i).
apply/existsPn => Z'; apply/negP => /andP[/forallP mvZ].
have okZ' i : (Z' i != s) && ok c (Z' i) (nx c s).
  by have /andP[] := mvZ i; apply: ok_step.
case/orP => [/existsP[i /eqP Zi] | /forallP/(_ (nx c s))].
  by have := okZ' i; rewrite Zi eqxx.
by rewrite nx_dom (negbTE (IH _ _ _)) // => i; case/andP: (okZ' i).
Qed.

Lemma escape_win k :
  (forall Z0 : cop_position G k, exists c s0, forall i, ok c (Z0 i) s0) -> ~ zombies_win G k.
Proof.
move=> cover [t /existsP[Z0 /forallP win]]; have [c [s0 okZ]] := cover Z0.
by move: (escape t okZ); rewrite win.
Qed.

End Escape.

End Game.
