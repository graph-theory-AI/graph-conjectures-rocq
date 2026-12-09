(** * The closure under substitution of 2-dicolourable digraphs

Let [small] be the class of oriented digraphs that have a dicolouring with 2 colours.  It is
closed under induced subdigraphs, and its dichromatic number is bounded by 2.  Its closure under
substitution contains, for each [n], a digraph [D] of clique number at most 2 with no dicolouring
with [n] colours ([level n]).  Clique number at most 2 is witnessed by an order of [D] in which
no three vertices are pairwise joined by backward arcs.

- [level 0]: a gadget is not empty.
- [level n] implies [level (n + 1)].  Let [G] be given by [level n], and let [H] be a
  triangle-free graph of chromatic number [n + 2] (an iterated Mycielskian).  Starting from the
  gadget of [H], substitute [G] for its slots, one at a time.  The digraph [D] that is obtained
  belongs to the closure, and its order (made from those of the gadget and of [G], see
  substitution.v) has no back triangle.  Let [col] be a dicolouring of [D] with [n + 1] colours.
  Each copy of [G] uses all colours, since [G] has no dicolouring with [n] colours.  Hence if
  [ab] is an edge of [H] and the vertices [a] and [b] of [D] have the same colour, then the
  directed triangle formed by [a], [b] and a vertex of the same colour in the copy of [G] put in
  the slot of [ab] is monochromatic: a contradiction.  So [col] properly colours [H] with
  [n + 1] colours, a contradiction.

Since the substitution closure is defined by literal substitutions, the slots are filled by an
induction on the list of the slots that remain, with the invariant [filling].

Following the write-up
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks/2310.04265__11/output.md
(gpt-5.6-sol), simplified: the class is that of all oriented 2-dicolourable digraphs (instead
of the induced subdigraphs of gadgets of triangle-free graphs), and only the lower bound on the
dichromatic number is proved. *)

From GraphTheory Require Import sgraph coloring digraph.
From mathcomp Require Import boot.
From GC.GraphLib Require Import misc chromatic mycielski digraph.
From GC.digraph.AX_tournament_clique_number_substitution_digraphs Require main.
From GC.digraph.AX_tournament_clique_number_substitution_digraphs Require Import
  dicoloring substitution gadget.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** The class *)

(** Oriented digraphs with a dicolouring with 2 colours. *)
Definition small (D : diGraph) : Prop := oriented D /\ dicolorable D 2.

Lemma small_induced_closed : main.digraph_induced_closed small.
Proof.
move=> D S [oD /dicolorableP[col dcol]]; split=> [x y|]; first exact: oD.
apply/dicolorableP; exists (col \o val).
by apply: (@dicoloring_pullback (induced S) D val) dcol.
Qed.

Lemma small_bounded : main.dichi_bounded small.
Proof. by exists (fun=> 2) => D [_ /dichromatic_number_le]. Qed.

Abbreviation closure := (main.subst_closure small).

Lemma closure_oriented D : closure D -> oriented D.
Proof. by elim=> [D' []|D1 u D2 _ o1 _ o2] //; apply: digraph_subst_oriented. Qed.

Lemma closure_gadget (H : sgraph) : closure (gadget H).
Proof.
by apply: main.subst_closure_base; split; [apply: gadget_oriented | apply: gadget_dicolorable].
Qed.

(** ** Filling the slots of a gadget *)

Section Fill.
Variables (n : nat) (H : sgraph).

(** The slots in [l] remain to be filled: [D] is a digraph of the closure, with an order [f]
    without back triangle, a vertex [vtx x] for each vertex [x] of [H], and a slot [slot e] for
    each [e] in [l], met by no backward arc and forming a directed triangle with the ends of [e].
    The ends of each edge of [H] whose slot is filled get distinct colours in each dicolouring
    with [n + 1] colours. *)
Record filling (l : seq (H * H)) (D : diGraph) (vtx : H -> D) (slot : H * H -> D)
    (f : D -> nat) : Prop := Filling {
  fill_closure : closure D;
  fill_inj : injective f;
  fill_free : back_triangle_free f;
  fill_slot_free : forall e w, e \in l -> ~~ back f (slot e) w;
  fill_triangle : forall e, e \in l ->
    [/\ vtx e.1 -- slot e, slot e -- vtx e.2 & vtx e.2 -- vtx e.1];
  fill_vtx_slot : forall x e, e \in l -> vtx x != slot e;
  fill_slot_inj : {in l &, injective slot};
  fill_col : forall col : D -> 'I_n.+1, dicoloring col ->
    forall a b, gadget_edge a b -> (a, b) \notin l -> col (vtx a) != col (vtx b) }.

(** At the start, all slots of the gadget of a triangle-free graph remain to be filled. *)
Lemma gadget_filling : triangle_free H ->
  filling (enum [pred e : H * H | gadget_edge e.1 e.2]) (fun x => inl x : gadget H) inr
    (@gadget_num H).
Proof.
move=> tf; split=> //.
- exact: closure_gadget.
- exact: gadget_num_inj.
- exact: gadget_back_free.
- by move=> e w _; rewrite gadget_back_slot.
- by move=> [a b]; rewrite mem_enum => /gadget_triangle.
- by move=> e e' _ _ [].
- by move=> col _ a b ab; rewrite mem_enum inE ab.
Qed.

Variables (G : diGraph) (y0 : G) (g : G -> nat).
Hypotheses (closure_G : closure G) (ncol_G : ~ dicolorable G n).
Hypotheses (g_inj : injective g) (g_free : back_triangle_free g).

(** Filling the first slot of the list with a copy of [G]. *)
Lemma fill_step e0 l (D : diGraph) (vtx : H -> D) slot f :
  e0 \notin l -> filling (e0 :: l) vtx slot f ->
  filling l (subst_lift (slot e0) y0 \o vtx) (subst_lift (slot e0) y0 \o slot)
    (subst_num (u := slot e0) f g).
Proof.
move=> e0l [cD f_inj f_free sl_free tri vs sl_inj col_ok].
have loopless := oriented_loopless (closure_oriented cD).
have in_l e : e \in l -> e \in e0 :: l by move=> el; rewrite inE el orbT.
have slot_u e : e \in l -> slot e != slot e0.
  move=> el; apply: contraNneq e0l => /(sl_inj _ _ (in_l _ el) (mem_head _ _)) <-.
  exact: el.
have lift_hom (y : G) := subst_lift_hom (slot e0) y loopless.
split.
- exact: main.subst_closure_step.
- exact: subst_num_inj.
- by apply: subst_back_free => // w; apply: sl_free; rewrite mem_head.
- by move=> e w el; apply: subst_lift_free => // [|z]; [apply: slot_u | apply/sl_free/in_l].
- by move=> e el; have [? ? ?] := tri e (in_l _ el); split; apply: lift_hom.
- by move=> x e el; apply: contra_neq (vs x e (in_l _ el)) => /subst_lift_inj.
- by move=> e e' el el' /subst_lift_inj; apply: sl_inj; apply: in_l.
move=> col dcol a b ab abl; have [e0E|e0N] := eqVneq e0 (a, b); last first.
  have dcolD : dicoloring (col \o subst_lift (slot e0) y0).
    exact: dicoloring_pullback (lift_hom y0) (fun _ _ e => e) dcol.
  by apply: (col_ok _ dcolD _ _ ab); rewrite inE negb_or eq_sym e0N.
subst e0; have [ua ub ba] := tri _ (mem_head _ _); apply/eqP => col_ab.
have dcolG : dicoloring (fun y : G => col (inr y)).
  by apply: (@dicoloring_pullback G (digraph_subst (slot (a, b)) G) inr) dcol.
have [y col_y] := dicoloring_onto ncol_G dcolG (col (subst_lift (slot (a, b)) y0 (vtx a))).
have lift_y w : w != slot (a, b) -> subst_lift (slot (a, b)) y0 w = subst_lift _ y w.
  by move=> wu; rewrite !subst_liftE.
have [au bu] : vtx a != slot (a, b) /\ vtx b != slot (a, b) by rewrite !vs ?mem_head.
apply: (dicoloring_triangle dcol (lift_hom y _ _ ua) (lift_hom y _ _ ub) (lift_hom y _ _ ba)).
  by rewrite /= -lift_y // subst_lift_u col_y.
by rewrite /= subst_lift_u -lift_y // col_y.
Qed.

Lemma fill l (D : diGraph) (vtx : H -> D) slot f : uniq l -> filling l vtx slot f ->
  exists (D' : diGraph) (vtx' : H -> D') slot' f', filling [::] vtx' slot' f'.
Proof.
elim: l D vtx slot f => [|e0 l IH] D vtx slot f; first by move=> _ F; exists D, vtx, slot, f.
by case/andP=> e0l ul /(fill_step e0l); apply: IH.
Qed.

End Fill.

(** ** Levels *)

(** Iterated Mycielskians of an edge. *)
Fixpoint myc (m : nat) : sgraph := if m is m'.+1 then mycielski (myc m') else 'K_2.

Definition myc_vertex m : myc m :=
  match m as k return myc k with 0 => (ord0 : 'K_2) | m'.+1 => mycielski_root (myc m') end.

Lemma myc_triangle_free m : triangle_free (myc m).
Proof.
elim: m => [|m tf] /=; last exact: triangle_free_mycielski.
by move=> [[|[|//]] ?] [[|[|//]] ?] [[|[|//]] ?].
Qed.

Lemma myc_chi m : m.+1 < χ([set: myc m]).
Proof.
elim: m => [|m IH]; last by rewrite /= (chi_mycielski (myc_vertex m)).
by rewrite chi_clique ?cardsT ?card_ord // => x y.
Qed.

(** A digraph of the closure, with clique number at most 2 (witnessed by an order) and no
    dicolouring with [n] colours. *)
Definition level n := exists D : diGraph,
  [/\ closure D, ~ dicolorable D n & exists f : D -> nat, injective f /\ back_triangle_free f].

Lemma level_base : level 0.
Proof.
exists (gadget (myc 0)); split; first exact: closure_gadget.
  by move=> [col _]; case: (col (inl ord0)).
exists (@gadget_num _); split; first exact: gadget_num_inj.
exact/gadget_back_free/myc_triangle_free.
Qed.

Lemma level_step n : level n -> level n.+1.
Proof.
move=> [G [cG ncol [g [g_inj g_free]]]].
have [y0 _|G0] := pickP (fun _ : G => true); last first.
  have le0 : #|G| <= n by rewrite eq_card0.
  case: ncol; apply/dicolorableP; exists (widen_ord le0 \o enum_rank).
  by exists (fun=> 0) => x; have := G0 x.
have [D [vtx [slot [f [cD f_inj f_free _ _ _ _ col_ok]]]]] :=
  fill y0 cG ncol g_inj g_free (enum_uniq _) (gadget_filling n (@myc_triangle_free n)).
exists D; split=> //; last by exists f.
move=> /dicolorableP[col dcol]; have := myc_chi n; rewrite ltnNge => /negP; apply.
apply/chi_leP; exists (col \o vtx); apply/proper_coloringP => a b /gadget_edgeP[] ab.
  exact: col_ok.
by rewrite eq_sym; apply: col_ok.
Qed.

Lemma levels n : level n.
Proof. by elim: n => [|n /level_step]; first exact: level_base. Qed.

(** ** Conclusion *)

Lemma disproof : ~ main.AX_tournament_clique_number_substitution_digraphs.
Proof.
move=> /(_ small small_induced_closed (fun D => @proj1 _ _) small_bounded)[F bound].
have [D [cD ncol [f [f_inj f_free]]]] := levels (\max_(i < 3) F i).
have le2 : main.diclique_number D < 3 := diclique_number_le2 f_inj f_free.
have := dichromatic_number_gt (oriented_loopless (closure_oriented cD)) ncol.
rewrite ltnNge => /negP; apply; apply: leq_trans (bound D cD) _.
exact: (leq_bigmax_cond (Ordinal le2)).
Qed.
