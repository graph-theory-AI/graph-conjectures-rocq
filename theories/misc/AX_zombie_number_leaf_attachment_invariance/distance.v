(** * Distances in a graph

The distance [graph_dist x] is characterized as the only function [d] such that [d x = 0],
[d] grows by at most 1 along an edge, every vertex [y != x] has a neighbour [z] with
[d z + 1 = d y], and [d < #|G|] ([graph_distE]).  A vertex at distance less than [#|G|] from [x]
is connected to [x] ([connect_graph_dist]). *)

From GraphTheory Require Import digraph sgraph.
From GC.misc.AX_zombie_number_leaf_attachment_invariance Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation ball := main.ball.
Abbreviation graph_dist := main.graph_dist.

Section Distance.
Variable G : sgraph.
Implicit Types x y z : G.

Lemma ballS k x y : reflect (exists2 z, z \in ball k x & z -*- y) (y \in ball k.+1 x).
Proof.
rewrite /ball iterS.
by apply: (iffP bigcupP) => -[z zin zy]; exists z; rewrite // in_cln in zy *.
Qed.

Lemma connect_ball k x y : y \in ball k x -> connect sedge x y.
Proof.
elim: k y => [|k IH] y; first by rewrite inE => /eqP->.
by case/ballS=> z /IH xz /orP[/eqP<- // | zy]; apply: connect_trans xz (connect1 zy).
Qed.

Lemma connect_graph_dist x y : graph_dist x y < #|G| -> connect sedge x y.
Proof.
rewrite /graph_dist; case: ex_minnP => m /orP[/connect_ball // | /eqP->].
by rewrite ltnn.
Qed.

Lemma graph_distE x (d : G -> nat) :
  d x = 0 -> (forall y z, y -- z -> d y <= (d z).+1) ->
  (forall y, y != x -> exists2 z, z -- y & (d z).+1 = d y) -> (forall y, d y < #|G|) ->
  forall y, graph_dist x y = d y.
Proof.
move=> dx lip par bnd.
have ballE k y : (y \in ball k x) = (d y <= k).
  elim: k y => [|k IH] y.
    by rewrite inE leqn0; case: eqVneq => [->|/par[z _ <-]]; rewrite ?dx.
  apply/ballS/idP => [[z] | dy].
    rewrite IH => dz /orP[/eqP<- | zy]; first exact: leqW.
    by rewrite sg_sym in zy; apply: leq_trans (lip _ _ zy) _.
  case: (leqP (d y) k) => [dyk | kdy]; first by exists y; rewrite ?IH ?dominates_refl.
  have /par[z zy dz] : y != x by apply: contraTneq kdy => ->; rewrite dx.
  by exists z; rewrite ?IH /dominates ?zy ?orbT // -ltnS dz.
move=> y; rewrite /graph_dist; case: ex_minnP => m Pm min.
apply/eqP; rewrite eqn_leq min ?ballE ?leqnn //=.
by case/orP: Pm => [|/eqP->]; [rewrite ballE | exact: ltnW].
Qed.

End Distance.
