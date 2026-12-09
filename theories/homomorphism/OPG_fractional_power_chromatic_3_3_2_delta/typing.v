(** * Types of the vertices

Let [S] be a maximal stable set maximizing the number [redges S] of edges outside [S], [p] an
injective map of the full vertices [Sf] of [S] to neighbours, and [f] the parents (a neighbour
in [S] of each vertex outside [S], with [f (p s) = s]).  There is a type [tau : G -> bool] such
that [tau s = tau (p s)] for [s] in [Sf], and each full vertex [x] outside [S] has a neighbour
[w != f x] of another type [typing].

Types are given to the classes [c v] ([c s = p s] for [s] in [Sf], [c v = v] otherwise), one
at a time: a class without a full vertex outside [S] (case A); a full vertex outside [S] that
has a typed neighbour [w != f x] (case B, opposite type); two adjacent vertices outside [S]
(case C, opposite types).  If none applies, the untyped vertices form a [Delta G]-regular
bipartite graph between [T] (in [S]) and [p @: T] (double counting), which has no edge to the
typed vertices.  For [y] in [p @: T], either the vertices at distance 2 from [y] have the same
neighbours as [y] (a complete bipartite component: give [y] and [f y] one type, the others the
other type), or swapping [y] into [S] gives a maximal stable set with more edges outside it. *)

From GraphTheory Require Import preliminaries digraph sgraph dom.
From GC.GraphLib Require misc.
From GC.homomorphism.OPG_fractional_power_chromatic_3_3_2_delta Require Import hall.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** The number of (oriented) edges with no end in [S]. *)
Abbreviation redges S := (misc.edge_count_between (~: S) (~: S)).

Section Typing.
Variables (G : sgraph) (S : {set G}) (p f : G -> G).
Implicit Types (x y s t u v w r : G) (A : {set G}) (sigma : G -> bool).

Let Sf := [set s in S | full s].

Hypothesis D2 : 1 < Delta G.
Hypothesis Smax : maxset (@stable G) S.
Hypothesis Sopt : forall S', maxset (@stable G) S' -> redges S' <= redges S.
Hypothesis pN : {in Sf, forall s, s -- p s}.
Hypothesis pinj : {in Sf &, injective p}.
Hypothesis fS : forall x, x \notin S -> f x \in S.
Hypothesis fN : forall x, x \notin S -> x -- f x.
Hypothesis fp : {in Sf, forall s, f (p s) = s}.

Lemma stS u v : u \in S -> v \in S -> ~~ u -- v.
Proof. by have /maximal_st_iff_st_dom[/stableP stS _] := Smax; apply: stS. Qed.

Lemma SfS s : s \in Sf -> s \in S.
Proof. by case/setIdP. Qed.

Lemma pS s : s \in Sf -> p s \notin S.
Proof. by move=> sf; apply: contraTN (pN sf) => psS; apply: stS psS; apply: SfS. Qed.

Lemma Sf_full s : s \in Sf -> full s.
Proof. by case/setIdP. Qed.

(** A full vertex has a neighbour other than [z]. *)
Lemma other_neigh x z : full x -> exists2 w, x -- w & w != z.
Proof.
move=> /eqP fx; have /subsetPn[w + wz] : ~~ (N(x) \subset [set z]).
  by apply: contraTN D2 => /subset_leq_card; rewrite fx cards1 -leqNgt.
by rewrite in_opn => xw; exists w; rewrite // -in_set1.
Qed.

(** The classes. *)
Definition cl v := if v \in Sf then p v else v.

Lemma cl_out x : x \notin S -> cl x = x.
Proof. by move=> xS; rewrite /cl inE (negbTE xS). Qed.

Lemma cl_Sf s : s \in Sf -> cl s = p s.
Proof. by rewrite /cl => ->. Qed.

Lemma cl_notin v : cl v \notin Sf.
Proof. by rewrite /cl; case: ifP => [/pS|/negbT//]; apply: contra; apply: SfS. Qed.

Lemma clK v : cl (cl v) = cl v.
Proof. by rewrite {1}/cl (negbTE (cl_notin v)). Qed.

(** A partial typing: the classes in [A] are typed by [sigma], and each typed full vertex
    outside [S] has a witness. *)
Definition witness A sigma x w := [&& x -- w, w != f x, cl w \in A & sigma (cl w) != sigma x].

Definition inv A sigma :=
  forall x, x \notin S -> full x -> x \in A -> exists w, witness A sigma x w.

Lemma inv_ext A A' sigma g : inv A sigma -> A \subset A' ->
  (forall x, x \notin S -> full x -> x \in A' -> x \notin A ->
     exists w, witness A' (fun r => if r \in A then sigma r else g r) x w) ->
  inv A' (fun r => if r \in A then sigma r else g r).
Proof.
move=> iA AA' new x xS fx xA'; case: (boolP (x \in A)) => xA; last exact: new.
have [w /and4P[xw wf wA sw]] := iA x xS fx xA.
by exists w; rewrite /witness xw wf (subsetP AA') //= wA xA.
Qed.

(** ** The stuck case *)

Section Stuck.
Variables (A : {set G}) (sigma : G -> bool) (v0 : G).
Hypothesis iA : inv A sigma.
Hypothesis v0A : cl v0 \notin A.
Hypothesis noA : forall r, cl r = r -> r \notin A -> (r \notin S) && full r.
Hypothesis noB : forall x w, x \notin S -> x \notin A -> x -- w -> w != f x -> cl w \notin A.
Hypothesis noC : forall x y, x \notin S -> y \notin S -> x \notin A -> y \notin A -> ~~ x -- y.

Let T := [set s in S | cl s \notin A].

Lemma T_Sf s : s \in T -> s \in Sf.
Proof.
rewrite inE => /andP[sS sA]; have /andP[] := noA (clK s) sA.
by rewrite /cl; case: ifP => // _; rewrite sS.
Qed.

Lemma pT s : s \in T -> (p s \notin S) && (p s \notin A).
Proof. by move=> sT; have sf := T_Sf sT; move: sT; rewrite inE cl_Sf // pS // => /andP[]. Qed.

(** An untyped vertex outside [S] is full, and its neighbours other than [f x] are in [T]. *)
Lemma out_untyped x : x \notin S -> x \notin A ->
  full x /\ forall w, x -- w -> w != f x -> w \in T.
Proof.
move=> xS xA; split; first by have /andP[] := noA (cl_out xS) xA.
move=> w xw wf; have wA := noB xS xA xw wf; rewrite inE wA andbT.
by apply: contraTT xw => wS; apply: noC; rewrite // -(cl_out wS).
Qed.

Lemma N_pT s : s \in T -> N(p s) \subset T.
Proof.
move=> sT; have /andP[psS psA] := pT sT; apply/subsetP => w; rewrite in_opn => psw.
have [<-|wf] := eqVneq (f (p s)) w; first by rewrite fp ?T_Sf.
by have [_] := out_untyped psS psA; apply; rewrite // eq_sym.
Qed.

(** Double counting: the vertices of [T] have all their neighbours in [p @: T]. *)
Lemma N_T s : s \in T -> N(s) \subset p @: T.
Proof.
move=> sT; pose P := p @: T.
have Pfull x : x \in P -> full x.
  by case/imsetP => s' s'T ->; have /andP[psS psA] := pT s'T; case: (out_untyped psS psA).
have Tinj : {in T &, injective p} by move=> a b /T_Sf a' /T_Sf b'; apply: pinj.
have E : \sum_(s' in T) #|N(s') :&: P| = \sum_(s' in T) #|N(s')|.
  rewrite sum_neighI; transitivity (\sum_(x in P) Delta G).
    apply: eq_bigr => x xP; rewrite (setIidPl _) ?(eqP (Pfull x xP)) //.
    by case/imsetP: xP => s' s'T ->; apply: N_pT.
  rewrite sum_nat_const card_in_imset // -sum_nat_const.
  by apply: eq_bigr => s' s'T; rewrite (eqP (Sf_full (T_Sf s'T))).
have [_] := leqif_sum (fun s' (_ : s' \in T) => subset_leqif_cards (subsetIl (N(s')) P)).
by rewrite E eqxx => /esym/forall_inP/(_ s sT)/eqP <-; apply: subsetIr.
Qed.

Lemma stuck : exists A' sigma', A \proper A' /\ inv A' sigma'.
Proof.
have [s0 s0T] : exists s0, s0 \in T.
  case: (boolP (v0 \in S)) => v0S; first by exists v0; rewrite inE v0S.
  have v0A' : v0 \notin A by rewrite -(cl_out v0S).
  have [fv0 Nv0] := out_untyped v0S v0A'.
  by have [w v0w wf] := other_neigh (f v0) fv0; exists w; apply: Nv0.
pose y := p s0; have s0f := T_Sf s0T; have /andP[yS yA] := pT s0T.
have fy : f y = s0 by rewrite fp.
have Ny := N_pT s0T; have [fully _] := out_untyped yS yA.
have s0y : s0 \in N(y) by rewrite in_opn sg_sym pN.
have yNN : y \in NS(N(y)) by apply/bigcupP; exists s0; rewrite // in_opn pN.
case: (boolP [forall u in N(y), forall x in N(u), N(x) \subset N(y)]) => [/forall_inP D1|].
  (* a complete bipartite component: [y] and [f y] get type [true], the others [false] *)
  exists (A :|: NS(N(y))), (fun r => if r \in A then sigma r else r == y); split.
    by apply/properP; split; [apply: subsetUl | exists y; rewrite // inE yNN orbT].
  apply: inv_ext; [exact: iA | exact: subsetUl | move=> x xS fx].
  rewrite inE => /orP[->//|/bigcupP[u uy ux]] xA; have uT := subsetP Ny u uy.
  have [s1 s1T ex] := imsetP (subsetP (N_T uT) x ux).
  have [{x ux xS fx xA ex}->|xy] := eqVneq x y.
    have [w yw wf] := other_neigh s0 fully; rewrite -in_opn in yw.
    have wT := subsetP Ny w yw; have /andP[_ pwA] := pT wT.
    exists w; rewrite /witness -in_opn yw fy wf cl_Sf ?T_Sf // inE (negbTE pwA) (negbTE yA).
    rewrite eqxx /=; apply/andP; split.
      by apply/bigcupP; exists w; rewrite // in_opn pN ?T_Sf.
    by apply: contraNneq wf => /eqP/pinj ->; rewrite ?T_Sf.
  have Nxy : N(x) = N(y).
    by apply/eqP; rewrite eqEcard (forall_inP (D1 u uy) x ux) (eqP fx) deg_le.
  exists s0; rewrite /witness -in_opn Nxy s0y cl_Sf // inE yNN orbT (negbTE yA) (negbTE xA).
  rewrite eqxx (negbTE xy) andbT ex fp ?T_Sf //.
  by apply: contraNneq xy => e; rewrite ex -e.
(* otherwise, swapping [y] into [S] gives more edges outside the stable set *)
move=> /forall_inPn[u uy /forall_inPn[x ux /subsetPn[t xt ty]]].
have uT := subsetP Ny u uy; have [s1 s1T ex] := imsetP (subsetP (N_T uT) x ux).
have /andP[xS xA] : (x \notin S) && (x \notin A) by rewrite ex pT.
have tS : t \in S.
  have [-> //|tf] := eqVneq t (f x); first exact: fS.
  by have [_ /(_ t)] := out_untyped xS xA; rewrite -in_opn => /(_ xt tf); rewrite inE => /andP[].
pose S2 := y |: (S :\: N(y)).
have stS2 : stable S2.
  apply/stableP => a b; rewrite !inE.
  move=> /orP[/eqP->|/andP[ay aS]] /orP[/eqP->|/andP[yb bS]]; rewrite ?sg_irrefl ?(sg_sym a) //.
  exact: stS.
have [S3 S3max S23] := maxset_exists stS2.
have /maximal_st_iff_st_dom[/stableP stS3 _] := S3max.
have inS3 a : a \in S -> a \notin N(y) -> a \in S3.
  by move=> aS ay; apply: (subsetP S23); rewrite !inE -in_opn ay aS orbT.
have yS3 : y \in S3 by apply: (subsetP S23); rewrite setU11.
have out a b : a -- b -> a \notin S -> b \notin S -> a \notin S3.
  move=> ab aS bS; have aA : a \in A.
    apply: contraTT ab => aA; have [_ Na] := out_untyped aS aA.
    have [fab|bf] := eqVneq (f a) b; first by move: bS; rewrite -fab fS.
    apply: contraNN bS => ab; rewrite eq_sym in bf.
    by have := Na b ab bf; rewrite inE => /andP[].
  have faT : f a \notin T.
    apply: contraTN aA => faT.
    have : a \in p @: T by apply: (subsetP (N_T faT)); rewrite in_opn sg_sym fN.
    by case/imsetP => s' s'T ->; have /andP[] := pT s'T.
  have faS3 : f a \in S3 by apply: inS3; [exact: fS | apply: contraNN faT; apply: (subsetP Ny)].
  by apply: contraTN (fN aS) => aS3; apply: stS3.
have : redges S < redges S3.
  apply: proper_card; apply/properP; split.
    apply/subsetP => -[a b]; rewrite !inE /= => /and3P[aS bS ab].
    by rewrite ab (out a b) // (out b a) // sg_sym.
  exists (u, x); rewrite !inE.
    rewrite -[(u, x).1]/u -[(u, x).2]/x -in_opn ux; apply/and3P; split=> //.
      by apply: contraTN uy => uS3; rewrite in_opn stS3.
    by apply: contraTN xt => xS3; rewrite in_opn stS3 // inS3.
  by rewrite -[(u, x).1]/u (SfS (T_Sf uT)).
by rewrite ltnNge Sopt.
Qed.

End Stuck.

(** ** The typing *)

Lemma step A sigma v0 : inv A sigma -> cl v0 \notin A ->
  exists A' sigma', A \proper A' /\ inv A' sigma'.
Proof.
move=> iA v0A.
case: (boolP [exists r, [&& cl r == r, r \notin A & (r \in S) || ~~ full r]]).
  (* case A: a class without full vertex outside [S] *)
  case/existsP => r /and3P[/eqP cr rA rSf].
  exists (r |: A), (fun r' => if r' \in A then sigma r' else true); split.
    by apply/properP; split; [apply: subsetUr | exists r; rewrite ?setU11].
  apply: inv_ext; [exact: iA | exact: subsetUr | move=> x xS fx].
  by rewrite in_setU1 => /orP[/eqP xr|->//]; move: rSf; rewrite -xr (negbTE xS) fx.
move=> /existsPn noA.
case: (boolP [exists x, exists w, [&& x \notin S, x \notin A, x -- w, w != f x & cl w \in A]]).
  (* case B: a typed witness *)
  case/existsP => x /existsP[w /and5P[xS xA xw wf wA]].
  exists (x |: A), (fun r => if r \in A then sigma r else ~~ sigma (cl w)); split.
    by apply/properP; split; [apply: subsetUr | exists x; rewrite ?setU11].
  apply: inv_ext; [exact: iA | exact: subsetUr | move=> x' x'S fx'].
  rewrite in_setU1 => /orP[/eqP->|->//] _; exists w; rewrite /witness xw wf.
  by rewrite wA (negbTE xA) (subsetP (subsetUr _ _) _ wA); case: (sigma _).
move=> /existsPn noB.
case: (boolP [exists x, exists y, [&& x \notin S, y \notin S, x \notin A, y \notin A & x -- y]]).
  (* case C: an edge outside [S] *)
  case/existsP => x /existsP[y /and5P[xS yS xA yA xy]].
  have nf z z' : z \notin S -> z' \notin S -> z != f z'.
    by move=> zS z'S; apply: contraNneq zS => ->; apply: fS.
  have AA' : A \subset x |: (y |: A) by apply/subsetP => a aA; rewrite !inE aA !orbT.
  exists (x |: (y |: A)), (fun r => if r \in A then sigma r else r == x); split.
    by apply/properP; split; last by exists x; rewrite ?setU11.
  apply: inv_ext; [exact: iA | exact: AA' | move=> z zS fz].
  rewrite !inE => /or3P[/eqP->|/eqP->|->//] _.
  - exists y; rewrite /witness xy nf // cl_out // !inE eqxx orbT (negbTE xA) (negbTE yA) eqxx.
    by rewrite [y == x]eq_sym (sg_edgeNeq xy).
  - exists x; rewrite /witness sg_sym xy nf // cl_out // !inE eqxx (negbTE xA) (negbTE yA).
    by rewrite [y == x]eq_sym (sg_edgeNeq xy).
move=> /existsPn noC.
apply: (stuck iA v0A) => [r cr rA|x w xS xA xw wf|x y xS yS xA yA].
- by have := noA r; rewrite cr eqxx rA /= negb_or negbK.
- by have /existsPn/(_ w) := noB x; rewrite xS xA xw wf.
- by have /existsPn/(_ y) := noC x; rewrite xS yS xA yA.
Qed.

Lemma typing : exists tau : G -> bool, {in Sf, forall s, tau s = tau (p s)} /\
  forall x, x \notin S -> full x -> exists2 w, x -- w & (w != f x) && (tau w != tau x).
Proof.
suff [A [sigma [iA Aall]]] : exists A sigma, inv A sigma /\ forall v, cl v \in A.
  exists (fun v => sigma (cl v)); split => [s sf|x xS fx]; first by rewrite -(cl_Sf sf) clK.
  have xA : x \in A by rewrite -(cl_out xS).
  have [w /and4P[xw wf _ sw]] := iA x xS fx xA.
  by exists w; rewrite // wf (cl_out xS).
suff IH n A sigma : #|~: A| < n -> inv A sigma ->
    exists A' sigma', inv A' sigma' /\ forall v, cl v \in A'.
  by apply: (IH _ set0 (fun=> true)) => [|x _ _]; rewrite ?ltnSn ?inE.
elim: n A sigma => // n IHn A sigma An iA.
case: (boolP [forall v, cl v \in A]) => [/forallP all|/forallPn[v vA]]; first by exists A, sigma.
have [A' [sigma' [AA' iA']]] := step iA vA.
apply: IHn iA'; have lt : #|~: A'| < #|~: A| by apply: proper_card; rewrite properC.
by rewrite ltnS in An; apply: leq_trans lt An.
Qed.

End Typing.
