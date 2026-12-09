(** * Labelling the vertices of a direct product of complete multipartite graphs

Let [G = H_0 x ... x H_n] with every [H_j] complete multipartite.  A vertex of [G] gets the label
[x : 'I_n.+1 -> 'I_k.+3] whose coordinate [j] is the part of its coordinate in [H_j].  Then two
vertices are adjacent iff their labels differ in every coordinate, and the number of vertices
of label [x] is the weight [\prod_j s j (x j)], where [s j a] is the size of the part [a] of
[H_j].  The parts of each factor are sorted by nonincreasing size.  Labels take [k.+3] values,
so that the labels 0, 1 and 2 always exist (parts may be empty).

This file defines labels, the quotient adjacency and the weights, and proves that every product
of complete multipartite graphs has such a labelling ([product_labelling]). *)

From GraphTheory Require Import digraph sgraph dom.
From GC.packing.AX_direct_product_multipartite_independence_equals_irredundance Require main.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Abbreviation is_complete_multipartite := main.is_complete_multipartite.
Abbreviation tensor_product_family := main.tensor_product_family.

(** ** Labels *)

Abbreviation label n k := {ffun 'I_n.+1 -> 'I_k.+3}.

Section Labels.
Variables n k : nat.
Implicit Types (x y : label n k) (B : {set label n k}).

(** Adjacency of the quotient graph [K_(k+3)^(n+1)]: labels differing in every coordinate. *)
Definition adjQ x y := [forall j, x j != y j].

(** A family of labels is independent if no two of its labels are adjacent. *)
Definition indep B := [forall x in B, forall y in B, ~~ adjQ x y].

(** [upd x i a] replaces the coordinate [i] of [x] by [a]. *)
Definition upd x i a : label n k := [ffun j => if j == i then a else x j].

(** The weight of a label for the part sizes [s]. *)
Definition wlab (s : 'I_n.+1 -> nat -> nat) x := \prod_j s j (x j).

Lemma indepP B : reflect {in B &, forall x y, ~~ adjQ x y} (indep B).
Proof.
apply: (iffP forall_inP) => [h x y xB yB|h x xB]; first exact: (forall_inP (h x xB)).
by apply/forall_inP => y; apply: h.
Qed.

Lemma updE x i a j : upd x i a j = if j == i then a else x j.
Proof. by rewrite ffunE. Qed.

Lemma upd_upd x i a b : upd (upd x i a) i b = upd x i b.
Proof. by apply/ffunP => j; rewrite !updE; case: eqP. Qed.

Lemma upd_id x i : upd x i (x i) = x.
Proof. by apply/ffunP => j; rewrite updE; case: eqP => // ->. Qed.

Lemma upd_inj x i : injective (upd x i).
Proof. by move=> a b /ffunP /(_ i); rewrite !updE eqxx. Qed.

Lemma upd_comm x i j a b : i != j -> upd (upd x i a) j b = upd (upd x j b) i a.
Proof.
move=> ij; apply/ffunP => l; rewrite !updE.
by case: (eqVneq l j) => [->|//]; rewrite eq_sym (negPf ij).
Qed.

End Labels.

(** A labelling of [G] with part sizes [s] (nonincreasing in each coordinate). *)
Definition labelling (G : sgraph) n k (lab : G -> label n k) (s : 'I_n.+1 -> nat -> nat) :=
  [/\ forall u v, u -- v = adjQ (lab u) (lab v),
      forall x, #|[set v | lab v == x]| = wlab s x
    & forall j a b, a <= b -> s j b <= s j a].

(** ** Sorting the parts of a complete multipartite graph *)

(** The parts are renumbered by nonincreasing size: [q v] is the rank of the part of [v]. *)
Lemma sorted_parts (H : sgraph) : is_complete_multipartite H ->
  exists q : H -> nat, (forall x y, x -- y = (q x != q y)) /\
    forall a b, a <= b -> #|[set v | q v == b]| <= #|[set v | q v == a]|.
Proof.
move=> [m [p pE]]; pose sz a := #|[set v | p v == a]|.
pose e := sort (fun a b => sz b <= sz a) (enum 'I_m).
have ee : perm_eq e (enum 'I_m) by apply: permEl; apply: perm_sort.
have mem_e a : a \in e by rewrite (perm_mem ee) mem_enum.
have ue : uniq e by rewrite (perm_uniq ee) enum_uniq.
have se : size e = m by rewrite (perm_size ee) size_enum_ord.
exists (fun v => index (p v) e); split=> [x y|a b ab].
  rewrite pE; congr (negb _); apply/eqP/eqP => [->//|/(congr1 (nth (p x) e))].
  by rewrite !nth_index ?mem_e.
have [bm|mb] := ltnP b m; last first.
  suff -> : [set v | index (p v) e == b] = set0 by rewrite cards0.
  apply/setP => v; rewrite !inE; apply/negbTE/eqP => ib.
  by have := index_mem (p v) e; rewrite mem_e se ib ltnNge mb.
pose a0 := Ordinal bm.
have eqi c : c < m -> [set v | index (p v) e == c] = [set v | p v == nth a0 e c].
  move=> cm; apply/setP => v; rewrite !inE.
  apply/eqP/eqP => [<-|->]; first by rewrite nth_index ?mem_e.
  by rewrite index_uniq ?se.
rewrite !eqi ?(leq_ltn_trans ab) //.
apply: (sorted_leq_nth (leT := fun a b => sz b <= sz a)) => //.
- by move=> c d f /= dc fd; apply: leq_trans dc.
- by apply: sort_sorted => c d; apply: leq_total.
- by rewrite inE se (leq_ltn_trans ab).
- by rewrite inE se.
Qed.

(** ** Labelling by natural numbers *)

Lemma forall_ord1 (P : pred 'I_1) : [forall j, P j] = P ord0.
Proof. by apply/forallP/idP => [|h j]; [apply | rewrite (ord1 j)]. Qed.

Lemma forall_ordS m (P : pred 'I_m.+1) :
  [forall j, P j] = P ord0 && [forall j : 'I_m, P (lift ord0 j)].
Proof.
apply/forallP/andP => [h|[h0 /forallP h] j]; first by split=> //; apply/forallP.
by case: (unliftP ord0 j) => [j'|] ->.
Qed.

(** Labels as functions to [nat], built along the nested product. *)
Lemma nat_labelling n (H : 'I_n.+1 -> sgraph) :
  (forall i, is_complete_multipartite (H i)) ->
  exists (lam : tensor_product_family H -> 'I_n.+1 -> nat) (s : 'I_n.+1 -> nat -> nat),
    [/\ forall u v, u -- v = [forall j, lam u j != lam v j],
        forall y : 'I_n.+1 -> nat,
          #|[set v | [forall j, lam v j == y j]]| = \prod_j s j (y j)
      & forall j a b, a <= b -> s j b <= s j a].
Proof.
elim: n H => [|n IH] H cmH; have [q [qE qM]] := sorted_parts (cmH ord0).
  exists (fun v _ => q v), (fun _ a => #|[set v | q v == a]|); split => //.
  - by move=> u v; rewrite forall_ord1.
  - by move=> y; rewrite big_ord1; apply: eq_card => v; rewrite !inE forall_ord1.
have [lam [s [lamE lamC lamM]]] := IH _ (fun i => cmH (lift ord0 i)).
pose L (v : tensor_product_family H) j :=
  if unlift ord0 j is Some j' then lam v.2 j' else q v.1.
exists L, (fun j => if unlift ord0 j is Some j' then s j' else fun a => #|[set v | q v == a]|).
split => [u v|y|j a b ab]; last by case: (unlift ord0 j) => [j'|]; [apply: lamM | apply: qM].
  rewrite forall_ordS {1 2}/L unlift_none.
  by under eq_forallb => j do rewrite /L liftK; rewrite -lamE -qE.
rewrite big_ord_recl unlift_none; under eq_bigr => j _ do rewrite liftK.
rewrite -lamC -cardsX; apply: eq_card => -[v0 v]; rewrite !inE forall_ordS {1}/L unlift_none.
by congr (_ && _); apply: eq_forallb => j; rewrite /L liftK.
Qed.

(** ** Labelling of the product *)

Theorem product_labelling n (H : 'I_n.+1 -> sgraph) :
  (forall i, is_complete_multipartite (H i)) ->
  exists k (lab : tensor_product_family H -> label n k) s, labelling lab s.
Proof.
move=> /nat_labelling[lam [s [lamE lamC lamM]]].
pose k := \sum_v \sum_j lam v j.
have lamk v j : lam v j < k.+3.
  rewrite ltnS -addn2 (leq_trans _ (leq_addr 2 k)) // /k (bigD1 v) //= (bigD1 j) //=.
  by rewrite -addnA leq_addr.
exists k, (fun v => [ffun j => inord (lam v j)]), s; split => // [u v|x].
  by rewrite lamE; apply: eq_forallb => j; rewrite !ffunE -val_eqE /= !inordK.
rewrite /wlab -(lamC (fun j => x j)); apply: eq_card => v; rewrite !inE.
apply/eqP/forallP => [<- j|e]; first by rewrite ffunE inordK.
by apply/ffunP => j; rewrite ffunE; apply/val_inj; rewrite /= inordK //; apply/eqP.
Qed.
