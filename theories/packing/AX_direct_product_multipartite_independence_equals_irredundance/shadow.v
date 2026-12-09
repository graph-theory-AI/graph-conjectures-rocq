(** * Weight defect of an independent family of labels

Assume that the labels 0, 1 and 2 have nonempty parts in every coordinate.  For every nonempty
independent family [A] of labels, there is an independent family [E] with
[2^(n+1) + W A <= W E + 2 rho A]: an independent family of rank [r] falls short of maximum
weight by at least [2^(n+1) - 2 r].

Proof: compress [A] into a down-set [D], of weight at least [W A] and rank at most [rho A].  The
sets [T] such that [D] contains the label [bset T] (0 on [T], 1 elsewhere) form an intersecting
family [F] of rank at most [rho D], by duality.  Extend [F] to an intersecting family [F*] of
size at least [2^n], and take for [E] the labels whose set of zeros is in [F*]; each new set of
zeros brings weight at least 2. *)

From GraphTheory Require Import digraph sgraph dom.
From GC.packing.AX_direct_product_multipartite_independence_equals_irredundance
  Require Import labelling compression tensor_rank.
From GC.GraphLib Require Import linear_algebra(rank_dual).
From mathcomp Require Import boot algebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.

Section Shadow.
Variables (n k : nat) (s : 'I_n.+1 -> nat -> nat) (c : 'I_k.+3 -> rat).
Hypotheses (s_mono : forall j a b, a <= b -> s j b <= s j a) (s2 : forall j, 0 < s j 2).
Hypotheses (c_inj : injective c) (c0 : c ord0 = 0%R).
Local Abbreviation label := (label n k).
Local Abbreviation W := (weight_set (wlab s)).
Local Abbreviation d := #|{ffun 'I_n.+1 -> bool}|.
Implicit Types (x y : label) (T U : {set 'I_n.+1}) (H : {set {set 'I_n.+1}}).

Let l0 : 'I_k.+3 := ord0.
Let l1 : 'I_k.+3 := Ordinal (isT : 1 < k.+3).
Let l2 : 'I_k.+3 := Ordinal (isT : 2 < k.+3).

(** The label equal to 0 on [T] and to 1 elsewhere. *)
Definition bset T : label := [ffun j => if j \in T then l0 else l1].

(** The coordinates where a label is 0. *)
Definition zeros x := [set j | x j == l0].

(** The labels whose set of zeros is in [H]. *)
Definition cyl H := [set x | zeros x \in H].

Lemma zeros_bset T : zeros (bset T) = T.
Proof. by apply/setP => j; rewrite !inE ffunE; case: (j \in T). Qed.

Lemma wlab_pos x : (forall j, x j <= 2) -> 0 < wlab s x.
Proof. by move=> x2; rewrite prodn_gt0 // => j; apply: leq_trans (s2 j) (s_mono j (x2 j)). Qed.

Lemma indep_cyl H : (forall T U, T \in H -> U \in H -> T :&: U != set0) -> indep (cyl H).
Proof.
move=> Hint; apply/indepP => x y; rewrite !inE => xH yH.
have /set0Pn[j] := Hint _ _ xH yH; rewrite !inE => /andP[/eqP xj /eqP yj].
by apply/forallPn; exists j; rewrite xj yj negbK.
Qed.

Lemma W_cyl H : W (cyl H) = \sum_(T in H) W (cyl [set T]).
Proof.
rewrite /weight_set (partition_big zeros (mem H)); first [by move=> x; rewrite inE | idtac].
by apply: eq_bigr => T TH; apply: eq_bigl => x; rewrite !inE; apply: andb_idl => /eqP->.
Qed.

(** A set of zeros other than [setT] carries weight at least 2. *)
Lemma W_cyl1 T : T != setT -> 2 <= W (cyl [set T]).
Proof.
move=> TT; have /subsetPn[j _ jT] : ~~ (setT \subset T) by rewrite subTset.
set x1 := bset T; set x2 := upd x1 j l2.
have x1C : x1 \in cyl [set T] by rewrite !inE zeros_bset.
have x2C : (x2 \in cyl [set T]) && (x2 != x1).
  rewrite !inE; apply/andP; split.
    apply/eqP/setP => i; rewrite !inE updE ffunE.
    case: (eqVneq i j) => [->|ij]; first by rewrite (negbTE jT).
    by case: (i \in T).
  by apply/eqP => /ffunP/(_ j); rewrite updE eqxx ffunE (negbTE jT).
have x1b i : x1 i <= 2 by rewrite ffunE; case: (i \in T).
have x2b i : x2 i <= 2 by rewrite updE; case: (i == j).
rewrite /weight_set (bigD1 x1 x1C) (bigD1 x2 x2C) /= addnA; apply: leq_trans (leq_addr _ _).
exact: (leq_add (wlab_pos x1b) (wlab_pos x2b)).
Qed.

Theorem weight_defect A : indep A -> A != set0 ->
  exists E : {set label}, indep E /\ d + W A <= W E + 2 * rho c A.
Proof.
move=> indA /set0Pn[x0 x0A]; set D := compress_all A.
have Dind : indep D.
  by apply: (compress_all_ind (P := fun B => indep B)) indA => i B; apply: indep_compress.
have DW : W A <= W D.
  apply: (compress_all_ind (P := fun B => W A <= W B)) => // i B /leq_trans; apply.
  exact: W_compress.
have Drho : rho c D <= rho c A.
  apply: (compress_all_ind (P := fun B => rho c B <= rho c A)) => // i B.
  exact: leq_trans (rho_compress _ c_inj c0 _).
have [x1 x1D] : exists x, x \in D.
  apply: (compress_all_ind (P := fun B => exists x, x \in B)) => [i B [x xB]|]; last by exists x0.
  by exists (upd x i ord0); apply: compress_nonempty.
have Ddown y x : x \in D -> (forall j, y j <= x j) -> y \in D.
  by move=> xD' yx; apply: (down_closed _ xD' yx) => i; apply: compressed_all.
set F := [set T | bset T \in D].
have FT : setT \in F by rewrite inE; apply: Ddown x1D _ => j; rewrite ffunE inE.
have Fup T U : T \subset U -> T \in F -> U \in F.
  rewrite !inE => TU /Ddown; apply => j; rewrite !ffunE; case: ifP => // jU.
  by rewrite ifF //; apply: contraFF (subsetP TU j) jU.
have Fint T U : T \in F -> U \in F -> T :&: U != set0.
  move=> TF UF; apply/negP => /eqP TU0.
  have : ~: U \in F by apply: Fup TF; rewrite -disjoints_subset -setI_eq0 TU0.
  have /indepP iD := Dind; rewrite !inE in UF *; move=> /(iD _ _ UF).
  apply/negP/negPn/forallP => j.
  by rewrite !ffunE inE; case: (j \in U).
have DE : D \subset cyl F.
  apply/subsetP => x xD; rewrite !inE; apply: Ddown xD _ => j; rewrite ffunE inE.
  by case: eqP => [->//|/eqP]; rewrite -val_eqE /= -lt0n.
have Frho : #|F| <= rho c D.
  have M0 T : T \in F -> ((0 : 'M[rat]_(1, d)) *m (zh c (bset (~: T)))^T = 0)%R.
    by rewrite mul0mx.
  have uv T U : T \in F -> U \in F ->
      ((z c (bset T) *m (zh c (bset (~: U)))^T) 0 0 == 0)%R = (T != U).
    move=> _ _; rewrite -[_ == 0%R]negbK dot_neq0 //; congr negb.
    apply/forallP/eqP => [h|<- j]; last by rewrite !ffunE inE; case: (j \in T).
    by apply/setP => j; move: (h j); rewrite !ffunE inE; case: (j \in T); case: (j \in U).
  have := rank_dual M0 uv; rewrite mxrank0 adds0mx_id => /leq_trans; apply.
  by apply: mxrankS; apply/sumsmx_subP => T; rewrite inE genmxE; apply: sub_zspan.
clearbody F; set Fs := F :|: [set T | (T \notin F) && (~: T \notin F) && (ord0 \in T)].
have Fsint T U : T \in Fs -> U \in Fs -> T :&: U != set0.
  rewrite !inE => /orP[TF|/andP[/andP[TF cTF] T0]] /orP[UF|/andP[/andP[UF cUF] U0]].
  - exact: Fint.
  - by apply: contraNneq cUF => TU0; apply: Fup TF; rewrite -disjoints_subset -setI_eq0 TU0.
  - by rewrite setIC; apply: contraNneq cTF => TU0; apply: Fup UF;
      rewrite -disjoints_subset -setI_eq0 TU0.
  - by apply/set0Pn; exists ord0; rewrite inE T0 U0.
have Fscard : d <= 2 * #|Fs|.
  have -> : d = #|[set: {set 'I_n.+1}]|.
    by rewrite card_ffun card_bool card_ord -powersetT card_powerset cardsT card_ord.
  rewrite mul2n -addnn.
  have h : #|Fs :|: [set ~: T | T in Fs]| <= #|Fs| + #|Fs|.
    by rewrite cardsU card_imset ?leq_subr //; apply: setC_inj.
  apply: leq_trans h; apply/subset_leq_card/subsetP => T _; rewrite in_setU.
  have cT : ~: T \in Fs -> T \in [set ~: T | T in Fs].
    by move=> cTF; apply/imsetP; exists (~: T); rewrite ?setCK.
  case: (boolP (T \in F)) => TF; first by rewrite inE TF.
  case: (boolP (~: T \in F)) => cTF; first by rewrite cT ?orbT // inE cTF.
  case: (boolP (ord0 \in T)) => T0; first by rewrite !inE (negbTE TF) (negbTE cTF) T0.
  by rewrite cT ?orbT // !inE setCK (negbTE cTF) TF T0.
have WFs : W (cyl F) + 2 * #|Fs :\: F| <= W (cyl Fs).
  rewrite [W (cyl Fs)]W_cyl (big_setID F) /= (setIidPr (subsetUl _ _)) -W_cyl leq_add2l.
  rewrite mulnC -sum_nat_const; apply: leq_sum => T; rewrite !inE => /andP[TF _].
  by apply: W_cyl1; apply: contraNneq TF => ->.
exists (cyl Fs); split; first exact: indep_cyl.
apply: (leq_trans (leq_add Fscard (leq_trans DW (leqwset _ DE)))).
rewrite -(cardsID F Fs) (setIidPr (subsetUl _ _)) mulnDr -addnA addnC leq_add //.
  by rewrite addnC.
by rewrite leq_mul2l (leq_trans Frho Drho) orbT.
Qed.

End Shadow.
