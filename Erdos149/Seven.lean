module

public import Erdos149.Triangle

/-!
# Seven (Erdős Problem #149)

`degree_seven_thm`, the public theorem `Erdos149.degree_seven` of `Solution.lean`: every
finite simple graph of maximum degree at most `7` has strong chromatic index at most `79`.

The modules up to `Triangle` are written for a general degree `d`, and at `(d, k) = (7, 79)` they
already colour the components that are not `7`-regular (`Order.seven_irregular`), the `7`-regular
components of girth at least `5` (`Girth.girth_component_thm`) and the `7`-regular components with
a triangle (`Triangle.triangle_component_thm`, the pair `(7, 79)` of `PairDK`). What they do not do
at `d = 7` is colour a triangle-free `7`-regular component with a `4`-cycle: there `square_demand`
may give the demand number `r = 4`, and the two-colouring step `Square.square_paint` needs
`(r + 1)(d - 1) < (r - 1) * 10`, which reads `30 < 30`.

This file closes that case. By the size of the witness set `J₀` of the demand, the five selected
branch vertices either have few enough induced edges for `Two.two`, or no single change of the
selection reduces that number and every selected vertex has at least two neighbours among the
others. In the latter case a double count (`rigid`) shows that every selected vertex has all of its
neighbours but one inside the selected branch parts, which gives a sixth precoloured edge (`sixth`)
and a third colour (`three`), enough for the savings condition of `Root.regular_root`.
-/

@[expose] public section

namespace Erdos149

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {k r : ℕ} {v : V} {I : Finset V} {f : V → V}

/-! ### Colouring the selected branch vertices -/

omit [Fintype V] in
/-- **A vertex with one neighbour.** A triangle-free graph on the selected vertices, indexed by a
set of at most five indices, is 2-colourable as soon as one selected vertex has at most one
neighbour among the others. -/
theorem two_low (tri : ∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I,
      G.Adj (f i) (f j) → G.Adj (f i) (f l) → ¬ G.Adj (f j) (f l))
    (card : I.card ≤ 5) (low : ∃ i ∈ I, hits G I f (f i) ≤ 1) :
    ∃ b : V → Bool, ∀ i ∈ I, ∀ j ∈ I, b i = b j → ¬ G.Adj (f i) (f j) := by
  obtain ⟨i, hi, h⟩ := low
  have sub := erase_subset i I
  obtain ⟨c, hc⟩ := two (G := G) (f := f) (I := I.erase i)
    (fun a ha j hj l hl => tri a (sub ha) j (sub hj) l (sub hl))
    (Or.inl (by rw [card_erase_of_mem hi]; omega))
  rw [hits_card] at h
  have next : ∃ a : Bool, ∀ j ∈ I, G.Adj (f i) (f j) → a ≠ c j := by
    by_cases ex : ∃ j ∈ I, G.Adj (f i) (f j)
    · obtain ⟨j, hj, ij⟩ := ex
      refine ⟨!c j, ?_⟩
      intro l hl il
      have jl := card_le_one.mp h j (mem_filter.mpr ⟨hj, ij⟩) l (mem_filter.mpr ⟨hl, il⟩)
      subst l; simp
    exact ⟨false, fun j hj ij => (ex ⟨j, hj, ij⟩).elim⟩
  obtain ⟨a, ha⟩ := next
  refine ⟨Function.update c i a, ?_⟩
  intro x hx y hy eq xy
  by_cases xi : x = i
  · subst x
    rw [Function.update_self, Function.update_of_ne (show y ≠ i by
      rintro rfl; exact xy.ne rfl)] at eq
    exact ha y hy xy eq
  rw [Function.update_of_ne xi] at eq
  by_cases yi : y = i
  · subst y
    rw [Function.update_self] at eq
    exact ha x hx xy.symm eq.symm
  rw [Function.update_of_ne yi] at eq
  exact hc x (mem_erase.mpr ⟨xi, hx⟩) y (mem_erase.mpr ⟨yi, hy⟩) eq xy

omit [Fintype V] in
/-- **Three colours.** A triangle-free graph on the selected vertices, indexed by a set of at most
five indices, is 3-colourable when the selected vertices span at most `10` adjacencies counted at
both ends. Triangle-freeness is needed: `K4` with two isolated vertices has `12 ≤ 2 * 6` and
chromatic number `4`. -/
theorem three (tri : ∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I,
      G.Adj (f i) (f j) → G.Adj (f i) (f l) → ¬ G.Adj (f j) (f l))
    (card : I.card ≤ 5) (small : mass G I f ≤ 10) :
    ∃ b : V → Fin 3, ∀ i ∈ I, ∀ j ∈ I, b i = b j → ¬ G.Adj (f i) (f j) := by
  by_cases low : ∃ i ∈ I, hits G I f (f i) ≤ 2
  · obtain ⟨i, hi, h⟩ := low
    have sub := erase_subset i I
    obtain ⟨c, hc⟩ := two (G := G) (f := f) (I := I.erase i)
      (fun a ha j hj l hl => tri a (sub ha) j (sub hj) l (sub hl))
      (Or.inl (by rw [card_erase_of_mem hi]; omega))
    rw [hits_card] at h
    let e : V → Fin 3 := fun x => if c x then 0 else 1
    have he : ∀ x ∈ I.erase i, ∀ y ∈ I.erase i, e x = e y → ¬ G.Adj (f x) (f y) := by
      intro x hx y hy hxy
      apply hc x hx y hy
      have hv : (if c x then (0 : Fin 3) else 1) = (if c y then (0 : Fin 3) else 1) := hxy
      by_cases cx : c x <;> by_cases cy : c y <;> simp [cx, cy] at hv ⊢
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
      (show ((I.filter fun x => G.Adj (f i) (f x)).image e).card < (univ : Finset (Fin 3)).card by
        exact (card_image_le.trans h).trans_lt (by simp))
    refine ⟨Function.update e i a, ?_⟩
    intro x hx y hy eq xy
    by_cases xi : x = i
    · subst x
      rw [Function.update_self, Function.update_of_ne (show y ≠ i by
        rintro rfl; exact xy.ne rfl)] at eq
      exact ha (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, xy⟩, eq.symm⟩)
    rw [Function.update_of_ne xi] at eq
    by_cases yi : y = i
    · subst y
      rw [Function.update_self] at eq
      exact ha (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, xy.symm⟩, eq⟩)
    rw [Function.update_of_ne yi] at eq
    exact he x (mem_erase.mpr ⟨xi, hx⟩) y (mem_erase.mpr ⟨yi, hy⟩) eq xy
  · push Not at low
    by_cases ne : I.Nonempty
    · exfalso
      obtain ⟨i, hi⟩ := ne
      have bound : ∀ j ∈ I, hits G I f (f j) ≤ (I.erase j).card := by
        intro j hj
        rw [hits_card]
        apply card_le_card
        intro x hx
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hx).1⟩
        intro e
        subst e
        exact G.loopless.irrefl _ (mem_filter.mp hx).2
      have bj := bound i hi
      have cardE : I.card = (I.erase i).card + 1 := by
        have := card_pos.mpr ⟨i, hi⟩
        rw [card_erase_of_mem hi]
        omega
      have m : I.card • (3 : ℕ) ≤ mass G I f := by
        calc I.card • (3 : ℕ) = ∑ _j ∈ I, 3 := (Finset.sum_const _).symm
          _ ≤ mass G I f := by
            unfold mass
            exact sum_le_sum fun j hj => low j hj
      rw [nsmul_eq_mul] at m
      have h4 : 3 + 1 ≤ I.card := (Nat.add_le_add (le_trans (low i hi) bj) (le_refl 1)).trans (le_of_eq cardE.symm)
      have big : (3 + 1) * 3 ≤ mass G I f := (Nat.mul_le_mul_right 3 h4).trans m
      exact absurd (le_trans big small) (by decide)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => 0, by simp⟩

/-- **Five precoloured edges, two colours.** From a 2-colouring of the selected vertices,
`Paint.paint` gives a precoloured matching of `5` branch edges with at most two colours, so
`4 + |col P| ≤ 1 + |P|`. -/
theorem paint_two (tri : NoTri C) (cv : G.connectedComponentMk v = C) (hk : 2 ≤ k)
    (sub : I ⊆ G.neighborFinset v) (card : I.card = 5)
    (pick : ∀ i ∈ I, f i ∈ branch G v i)
    (priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj (f i) j)
    (b : V → Bool) (hb : ∀ i ∈ I, ∀ j ∈ I, b i = b j → ¬ G.Adj (f i) (f j)) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧ 4 + (P.image c).card ≤ 1 + P.card := by
  let a : Fin k := ⟨0, by omega⟩
  let z : Fin k := ⟨1, by omega⟩
  let g := fun i => if b i then a else z
  have proper (i) (hi : i ∈ I) (j) (hj : j ∈ I) (eq : g i = g j) : ¬ G.Adj (f i) (f j) := by
    apply hb i hi j hj
    have e := congrArg Fin.val eq
    cases bi : b i <;> cases bj : b j <;> simp [g, bi, bj, a, z] at e ⊢
  obtain ⟨P, c, near, ma, valid, pn, pc⟩ := paint tri cv sub pick priv g proper
  have inc : I.image g ⊆ {a, z} := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    unfold g
    split <;> simp
  have := pc.trans ((card_le_card inc).trans card_le_two)
  refine ⟨P, c, near, ma, valid, ?_⟩
  rw [pn, card]
  omega

/-- **Six precoloured edges, three colours.** From a 3-colouring of six selected branch vertices,
`Paint.paint` gives a precoloured matching of `6` branch edges with at most three colours, so
`4 + |col P| ≤ 1 + |P|`. -/
theorem paint_six (tri : NoTri C) (cv : G.connectedComponentMk v = C) (hk : 3 ≤ k)
    {J : Finset V} {g' : V → V} (sub : J ⊆ G.neighborFinset v) (card : J.card = 6)
    (pick : ∀ i ∈ J, g' i ∈ branch G v i)
    (priv : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ G.Adj (g' i) j)
    (b : V → Fin 3) (hb : ∀ i ∈ J, ∀ j ∈ J, b i = b j → ¬ G.Adj (g' i) (g' j)) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧ 4 + (P.image c).card ≤ 1 + P.card := by
  let e : Fin 3 → Fin k := Fin.castLE hk
  let g : V → Fin k := fun x => e (b x)
  have einj : Set.InjOn e (univ : Finset (Fin 3)) := fun a _ b' _ h => Fin.castLE_injective hk h
  have proper : ∀ i ∈ J, ∀ j ∈ J, g i = g j → ¬ G.Adj (g' i) (g' j) := by
    intro i hi j hj eq
    exact hb i hi j hj (Fin.castLE_injective hk eq)
  obtain ⟨P, c, near, ma, valid, pn, pc⟩ := paint tri cv sub pick priv g proper
  have inc : J.image g ⊆ (univ : Finset (Fin 3)).image e := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b x, mem_univ _, rfl⟩
  have three' : ((univ : Finset (Fin 3)).image e).card ≤ 3 := by
    rw [Finset.card_image_of_injOn einj]; simp
  have := pc.trans ((card_le_card inc).trans three')
  refine ⟨P, c, near, ma, valid, ?_⟩
  rw [pn, card]
  omega

/-! ### The private part of a branch -/

/-- The neighbours of `w` other than `v` that lie on no `4`-cycle through `v`: they are adjacent to
no other neighbour of `v`. -/
def privatePart (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Finset V :=
  branch G v w \ shared G v w

lemma privatePart_subset (v w : V) : privatePart G v w ⊆ branch G v w := sdiff_subset

lemma shared_subset (v w : V) : shared G v w ⊆ branch G v w := filter_subset _ _

lemma privatePart_size {w : V} {d : ℕ} (vw : G.Adj v w) (dw : G.degree w = d) :
    (privatePart G v w).card = (d-1) - (shared G v w).card := by
  simp only [privatePart]
  rw [card_sdiff_of_subset (shared_subset v w), branch_size vw dw]

lemma privatePart_private {w x : V} (hx : x ∈ privatePart G v w) {j : V}
    (hj : j ∈ G.neighborFinset v) (jw : j ≠ w) : ¬ G.Adj x j := by
  intro adj
  obtain ⟨hb, hs⟩ := mem_sdiff.mp hx
  exact hs (mem_filter.mpr ⟨hb, j, mem_erase.mpr ⟨jw, hj⟩, adj⟩)

/-! ### Rigidity of a selection without a light vertex -/

/-- **Rigidity.** Five neighbours `i` of the root, each with a private part `W i` of at least three
vertices, pairwise disjoint, and a selection `f i ∈ W i` that no single change improves. If every
`f i` has at least two neighbours among the `f j`, `j ≠ i`, then each `f j` is adjacent to `j` and
to six vertices of `U = ⋃ W i`, and to nothing else. -/
theorem rigid (tri : NoTri C) (cv : G.connectedComponentMk v = C)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = 7)
    {W : V → Finset V}
    (card : I.card = 5) (sub : I ⊆ G.neighborFinset v)
    (sz : ∀ i ∈ I, 3 ≤ (W i).card) (inside : ∀ i ∈ I, W i ⊆ branch G v i)
    (priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ¬ G.Adj x j)
    (fin : ∀ i ∈ I, f i ∈ W i) (opt : ∀ i ∈ I, ∀ x ∈ W i, hits G I f (f i) ≤ hits G I f x)
    (high : ∀ i ∈ I, 2 ≤ hits G I f (f i)) :
    ∀ j ∈ I, ∀ z, G.Adj (f j) z → z = j ∨ z ∈ I.biUnion W := by
  have iv (i) (hi : i ∈ I) := (G.mem_neighborFinset _ _).mp (sub hi)
  have fja (j) (hj : j ∈ I) : G.Adj (f j) j :=
    ((G.mem_neighborFinset _ _).mp (mem_erase.mp (inside j hj (fin j hj))).2).symm
  have cfj (j) (hj : j ∈ I) : G.connectedComponentMk (f j) = C :=
    (ConnectedComponent.sound (fja j hj).reachable).trans
      ((ConnectedComponent.sound (iv j hj).symm.reachable).trans cv)
  have ind (i) (hi : i ∈ I) (j) (hj : j ∈ I) : ¬ G.Adj i j := tri v cv i j (iv i hi) (iv j hj)
  have dis : (I : Set V).PairwiseDisjoint W := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun x xi xj => priv i hi j hj ne x xi
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (inside j hj xj)).2).symm
  have lift (i) (hi : i ∈ I) : (W i).card * hits G I f (f i) ≤ ∑ x ∈ W i, hits G I f x :=
    le_trans (le_of_eq (Finset.sum_const _).symm) (sum_le_sum fun x hx => opt i hi x hx)
  have swap : ∑ x ∈ I.biUnion W, hits G I f x =
      ∑ j ∈ I, ∑ x ∈ I.biUnion W, if G.Adj x (f j) then 1 else 0 := by
    unfold hits
    rw [sum_comm]
  have cardf (j : V) : (∑ x ∈ I.biUnion W, if G.Adj x (f j) then 1 else 0) =
      ((I.biUnion W).filter fun x => G.Adj x (f j)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have incl (j) (hj : j ∈ I) :
      ((I.biUnion W).filter fun x => G.Adj x (f j)) ⊆ (G.neighborFinset (f j)).erase j := by
    intro x hx
    obtain ⟨xu, adj⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_, (G.mem_neighborFinset _ _).mpr adj.symm⟩
    intro e
    subst e
    obtain ⟨i, hi, xi⟩ := mem_biUnion.mp xu
    exact ind i hi _ hj ((G.mem_neighborFinset _ _).mp (mem_erase.mp (inside i hi xi)).2)
  have col (j) (hj : j ∈ I) : ((I.biUnion W).filter fun x => G.Adj x (f j)).card ≤ 7 - 1 :=
    (card_le_card (incl j hj)).trans (by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (fja j hj)), card_neighborFinset_eq_degree,
        reg _ (cfj j hj)])
  have lower : 5 * 6 ≤ ∑ x ∈ I.biUnion W, hits G I f x := by
    rw [sum_biUnion dis]
    calc 5 * 6 ≤ ∑ i ∈ I, 3 * 2 := by rw [Finset.sum_const, nsmul_eq_mul, card]; omega
      _ ≤ ∑ i ∈ I, ∑ x ∈ W i, hits G I f x :=
        sum_le_sum fun i hi => (Nat.mul_le_mul (sz i hi) (high i hi)).trans (lift i hi)
  have upper : ∑ j ∈ I, ((I.biUnion W).filter fun x => G.Adj x (f j)).card ≤ 5 * 6 := by
    calc _ ≤ ∑ j ∈ I, (7 - 1) := sum_le_sum fun j hj => col j hj
      _ = 5 * 6 := by rw [Finset.sum_const, nsmul_eq_mul, card]; omega
  have total30 : 5 * 6 ≤ ∑ j ∈ I, ((I.biUnion W).filter fun x => G.Adj x (f j)).card := by
    rw [sum_congr rfl (fun j _ => (cardf j).symm), ← swap]
    exact lower
  have each (j) (hj : j ∈ I) : ((I.biUnion W).filter fun x => G.Adj x (f j)).card = 7 - 1 := by
    by_contra ne
    have rest : ∑ j' ∈ I.erase j, ((I.biUnion W).filter fun x => G.Adj x (f j')).card ≤ 4 * 6 := by
      calc _ ≤ ∑ j' ∈ I.erase j, (7 - 1) := sum_le_sum fun j' hj' => col j' (mem_of_mem_erase hj')
        _ = 4 * 6 := by
          rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem hj, card]; omega
    have total : (∑ j' ∈ I, ((I.biUnion W).filter fun x => G.Adj x (f j')).card) =
        ∑ j' ∈ I.erase j, ((I.biUnion W).filter fun x => G.Adj x (f j')).card +
          ((I.biUnion W).filter fun x => G.Adj x (f j)).card :=
      (sum_erase_add _ _ hj).symm
    have hlt : ((I.biUnion W).filter fun x => G.Adj x (f j)).card < 7 - 1 :=
      lt_of_le_of_ne (col j hj) ne
    have hb : ((I.biUnion W).filter fun x => G.Adj x (f j)).card ≤ 7 - 1 - 1 :=
      Nat.le_sub_of_add_le (show ((I.biUnion W).filter fun x => G.Adj x (f j)).card + 1 ≤ 7 - 1 from hlt)
    have bound : (∑ j' ∈ I, ((I.biUnion W).filter fun x => G.Adj x (f j')).card) ≤
        4 * 6 + (7 - 1 - 1) := by
      rw [total]
      exact Nat.add_le_add rest hb
    have absurd : 5 * 6 ≤ 4 * 6 + (7 - 1 - 1) := le_trans total30 bound
    omega
  intro j hj z adj
  by_cases zj : z = j
  · exact Or.inl zj
  refine Or.inr ?_
  have size : ((G.neighborFinset (f j)).erase j).card ≤
      ((I.biUnion W).filter fun x => G.Adj x (f j)).card := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (fja j hj)), card_neighborFinset_eq_degree,
      reg _ (cfj j hj), each j hj]
  have zf : z ∈ (G.neighborFinset (f j)).erase j :=
    mem_erase.mpr ⟨zj, (G.mem_neighborFinset _ _).mpr adj⟩
  rw [← eq_of_subset_of_card_le (incl j hj) size] at zf
  exact (mem_filter.mp zf).1

/-- **The sixth edge.** Under the conclusion of `rigid`, a vertex `y` of the private part of the
branch of a further neighbour `u` of the root is adjacent to no `f j`. -/
theorem sixth (tri : NoTri C) (cv : G.connectedComponentMk v = C) {u y : V}
    (uv : G.Adj u v) (yu : G.Adj y u) (uy : u ∉ I)
    (yfree : ∀ j ∈ G.neighborFinset v, j ≠ u → ¬ G.Adj y j)
    (sub : I ⊆ G.neighborFinset v) {W : V → Finset V}
    (inside : ∀ i ∈ I, W i ⊆ branch G v i)
    (R : ∀ j ∈ I, ∀ z, G.Adj (f j) z → z = j ∨ z ∈ I.biUnion W) :
    ∀ j ∈ I, ¬ G.Adj y (f j) := by
  have yv : ¬ G.Adj v y := fun h => tri v cv u y uv.symm h yu.symm
  intro j hj adj
  rcases R j hj y adj.symm with e | mem
  · exact yv (by rw [e]; exact (G.mem_neighborFinset _ _).mp (sub hj))
  obtain ⟨i, hi, yi⟩ := mem_biUnion.mp mem
  exact yfree i (sub hi) (fun e => uy (by rw [e] at hi; exact hi))
    ((G.mem_neighborFinset _ _).mp (mem_erase.mp (inside i hi yi)).2).symm

/-- **The bound of `Exchange.few_edges` for a given selection.** If `f i ∈ W i` and no single change
of `f` reduces the induced mass, then `m * mass ≤ |I| * (d - 1)`. Same count as `few_edges`. -/
theorem mass_bound {W : V → Finset V} {m d : ℕ} (hd : G.maxDegree ≤ d)
    (_sub : I ⊆ G.neighborFinset v)
    (size : ∀ i ∈ I, m ≤ (W i).card) (_pos : 0 < m)
    (inside : ∀ i ∈ I, W i ⊆ branch G v i)
    (priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ¬ G.Adj x j)
    (tri : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (fin : ∀ i ∈ I, f i ∈ W i) (best : ∀ i ∈ I, ∀ x ∈ W i, hits G I f (f i) ≤ hits G I f x) :
    m * mass G I f ≤ I.card * (d-1) := by
  have link (i) (hi : i ∈ I) (x) (hx : x ∈ W i) : G.Adj i x :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp (inside i hi hx)).2
  have dis : (I : Set V).PairwiseDisjoint W := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun x xi xj => priv i hi j hj ne x xi (link j hj x xj).symm
  let U := I.biUnion W
  have col (j) (hj : j ∈ I) : (∑ x ∈ U, if G.Adj x (f j) then 1 else 0) ≤ d-1 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have incl : U.filter (fun x => G.Adj x (f j)) ⊆ (G.neighborFinset (f j)).erase j := by
      intro x hx
      obtain ⟨xu,h⟩ := mem_filter.mp hx
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp xu
      exact mem_erase.mpr ⟨fun e => tri i hi j hj (e ▸ link i hi x xi),
        (G.mem_neighborFinset _ _).mpr h.symm⟩
    apply (card_le_card incl).trans
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (link j hj _ (fin j hj)).symm),
      card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right ((G.degree_le_maxDegree _).trans hd) _
  calc
    _ = ∑ i ∈ I, m * hits G I f (f i) := by rw [mass,mul_sum]
    _ ≤ ∑ i ∈ I, ∑ x ∈ W i, hits G I f x := by
      apply sum_le_sum
      intro i hi
      apply (Nat.mul_le_mul_right _ (size i hi)).trans
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum (s := W i) (f := fun _ => hits G I f (f i)) (g := hits G I f) (best i hi))
    _ = ∑ x ∈ U, hits G I f x := (sum_biUnion dis).symm
    _ ≤ _ := by
      unfold hits
      rw [sum_comm]
      simpa only [sum_const,smul_eq_mul] using sum_le_sum col

/-! ### The demand number four at degree seven -/

/-- **Five private vertices with room.** Five neighbours of the root with pairwise private branch
parts of at least four vertices each give a precoloured matching of five branch edges with at most
two colours. -/
theorem paint_five (hd : G.maxDegree ≤ 7) (tri : NoTri C) (cv : G.connectedComponentMk v = C)
    (hk : 2 ≤ k) {W : V → Finset V}
    (sub : I ⊆ G.neighborFinset v) (card : I.card = 5)
    (sz : ∀ i ∈ I, 4 ≤ (W i).card) (inside : ∀ i ∈ I, W i ⊆ branch G v i)
    (priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ¬ G.Adj x j) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧ 4 + (P.image c).card ≤ 1 + P.card := by
  have vi (i) (hi : i ∈ I) := (G.mem_neighborFinset _ _).mp (sub hi)
  obtain ⟨g, ok, mass'⟩ := few_edges (d := 7) (m := 4) hd sub sz (by omega) inside priv
    (fun i hi j hj => tri v cv i j (vi i hi) (vi j hj))
  have tiny : mass G I g < 10 := by rw [card] at mass'; omega
  obtain ⟨b, hb⟩ := two (G := G) (f := g) (I := I)
    (fun i hi j hj l hl => tri (g i) ((ConnectedComponent.sound
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (inside i hi (ok i hi))).2).symm.reachable).trans
      ((ConnectedComponent.sound (vi i hi).symm.reachable).trans cv)) (g j) (g l)) (Or.inr tiny)
  exact paint_two (f := g) tri cv hk sub card (fun i hi => inside i hi (ok i hi))
    (fun i hi j hj ne => priv i hi j hj ne (g i) (ok i hi)) b hb

/-- **The demand number `4` at degree `7`.** If every nonempty `J` of neighbours of the root has a
member `w` with `|J| ≤ 4 + q(w)`, and the nonempty `J₀` has `4 + q(w) ≤ |J₀|` for all its members,
then a precoloured branch matching `P` with `4 + |col P| ≤ 1 + |P|` exists; with the first
hypothesis this is the savings condition of `Root.regular_root`. -/
theorem four_paint (hd : G.maxDegree ≤ 7) (tri : NoTri C) (cv : G.connectedComponentMk v = C)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = 7) (hk : 3 ≤ k)
    {J₀ : Finset V} (ss : J₀ ⊆ G.neighborFinset v) (nj : J₀.Nonempty)
    (deficit : ∀ w ∈ J₀, 4 + (shared G v w).card ≤ J₀.card) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧ 4 + (P.image c).card ≤ 1 + P.card := by
  have Ncard : (G.neighborFinset v).card = 7 := reg v cv
  have vi (i) (hi : i ∈ G.neighborFinset v) := (G.mem_neighborFinset _ _).mp hi
  have ci (i) (hi : i ∈ G.neighborFinset v) :=
    (ConnectedComponent.sound (vi i hi).symm.reachable).trans cv
  have low4 : 4 ≤ J₀.card := by
    have := deficit nj.choose nj.choose_spec
    omega
  have hig : J₀.card ≤ 7 := (card_le_card ss).trans Ncard.le
  rcases (show J₀.card = 4 ∨ 5 ≤ J₀.card by omega) with h4 | h5
  · obtain ⟨u, hu, uj⟩ := exists_mem_notMem_of_card_lt_card
      (show J₀.card < (G.neighborFinset v).card by rw [h4, Ncard]; decide)
    have inc : insert u J₀ ⊆ G.neighborFinset v := insert_subset hu ss
    have inN {i : V} (hi : i ∈ insert u J₀) : i ∈ G.neighborFinset v := inc hi
    have emptyJ : ∀ i ∈ J₀, shared G v i = ∅ := by
      intro i hi
      have di := deficit i hi
      rw [h4] at di
      exact Finset.card_eq_zero.mp (by omega)
    have privA : ∀ i ∈ insert u J₀, ∀ j ∈ insert u J₀, i ≠ j → ∀ x ∈ branch G v i, ¬ G.Adj x j := by
      intro i hi j hj ne x hx adj
      have xnotv : x ≠ v := by
        intro e
        rw [e] at hx
        exact (mem_erase.mp hx).1 rfl
      have xadj : G.Adj i x := (G.mem_neighborFinset _ _).mp (mem_erase.mp hx).2
      rcases mem_insert.mp hj with ju | hjJ
      · rw [ju] at adj ne
        have hiJ : i ∈ J₀ := (mem_insert.mp hi).resolve_left (fun e => (ne e).elim)
        have xs : x ∈ shared G v i := mem_filter.mpr ⟨hx, u, mem_erase.mpr ⟨Ne.symm ne, hu⟩, adj⟩
        simp [emptyJ i hiJ] at xs
      · have xbj : x ∈ branch G v j :=
          mem_erase.mpr ⟨xnotv, (G.mem_neighborFinset _ _).mpr adj.symm⟩
        have xs : x ∈ shared G v j :=
          mem_filter.mpr ⟨xbj, i, mem_erase.mpr ⟨ne, inN hi⟩, xadj.symm⟩
        simp [emptyJ j hjJ] at xs
    have sizes : ∀ i ∈ insert u J₀, 4 ≤ (branch G v i).card := by
      intro i hi
      rw [branch_size (vi i (inc hi)) (reg i (ci i (inc hi)))]
      omega
    exact paint_five hd tri cv (by omega) inc (by rw [card_insert_of_notMem uj, h4]) sizes
      (fun _ _ => Subset.rfl) privA
  · obtain ⟨I, subI, cardI⟩ := exists_subset_card_eq h5
    have IN : I ⊆ G.neighborFinset v := subI.trans ss
    have deficitI : ∀ w ∈ I, 4 + (shared G v w).card ≤ J₀.card := fun w hw => deficit w (subI hw)
    have sizes : ∀ i ∈ I, 10 - J₀.card ≤ (privatePart G v i).card := by
      intro i hi
      rw [privatePart_size (vi i (IN hi)) (reg i (ci i (IN hi)))]
      have := deficitI i hi
      omega
    have inside : ∀ i ∈ I, privatePart G v i ⊆ branch G v i := fun i _ => privatePart_subset v i
    have privN : ∀ i ∈ I, ∀ x ∈ privatePart G v i, ∀ j ∈ G.neighborFinset v, j ≠ i → ¬ G.Adj x j :=
      fun i _ x hx j hj jne => privatePart_private hx hj jne
    have priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ privatePart G v i, ¬ G.Adj x j :=
      fun i hi j hj ne x hx => privN i hi x hx j (IN hj) ne.symm
    rcases (show J₀.card = 5 ∨ J₀.card = 6 ∨ J₀.card = 7 by omega) with h | h | h
    · exact paint_five hd tri cv (by omega) IN cardI
        (fun i hi => by have := sizes i hi; rw [h] at this; omega) inside priv
    · exact paint_five hd tri cv (by omega) IN cardI
        (fun i hi => by have := sizes i hi; rw [h] at this; omega) inside priv
    · rw [h] at sizes deficitI
      have Jeq : J₀ = G.neighborFinset v := eq_of_subset_of_card_le ss (by rw [h, Ncard])
      have sz3 : ∀ i ∈ I, 3 ≤ (privatePart G v i).card := by
        intro i hi
        have := sizes i hi
        omega
      have q3 : ∀ w ∈ G.neighborFinset v, (shared G v w).card ≤ 3 := by
        intro w hw
        have := deficit w (by rw [Jeq]; exact hw)
        rw [h] at this
        omega
      obtain ⟨u, hu, uI⟩ : ∃ u ∈ G.neighborFinset v, u ∉ I := by
        have : I.card < (G.neighborFinset v).card := by rw [cardI, Ncard]; decide
        exact exists_mem_notMem_of_card_lt_card this
      have upos : 0 < (privatePart G v u).card := by
        rw [privatePart_size (vi u hu) (reg u (ci u hu))]
        have := q3 u hu
        omega
      obtain ⟨y, hy⟩ := card_pos.mp upos
      obtain ⟨g, ok, opt⟩ := optimum (G := G) (I := I) (W := privatePart G v)
        (fun i hi => card_pos.mp (show 0 < (privatePart G v i).card by
          have := sz3 i hi; omega))
      have fI : ∀ i ∈ I, g i ∈ branch G v i := fun i hi => inside i hi (ok i hi)
      have tfree : ∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I,
          G.Adj (g i) (g j) → G.Adj (g i) (g l) → ¬ G.Adj (g j) (g l) := by
        intro i hi j hj l hl
        exact tri (g i) ((ConnectedComponent.sound
          ((G.mem_neighborFinset _ _).mp (mem_erase.mp (fI i hi)).2).symm.reachable).trans
          ((ConnectedComponent.sound (vi i (IN hi)).symm.reachable).trans cv)) (g j) (g l)
      have massb : 3 * mass G I g ≤ I.card * (7 - 1) :=
        mass_bound (d := 7) (m := 3) hd IN sz3 (by decide)
          (fun i hi => privatePart_subset v i) priv
          (fun i hi j hj => tri v cv i j (vi i (IN hi)) (vi j (IN hj))) (fun i hi => ok i hi) opt
      have m10 : mass G I g ≤ 10 := by rw [cardI] at massb; omega
      by_cases low : ∃ i ∈ I, hits G I g (g i) ≤ 1
      · obtain ⟨b, hb⟩ := two_low (G := G) (f := g) (I := I) tfree (le_of_eq cardI) low
        exact paint_two (f := g) tri cv (by omega) IN cardI fI
          (fun i hi j hj ne => priv i hi j hj ne (g i) (ok i hi)) b hb
      · push Not at low
        have R := rigid (W := privatePart G v) tri cv reg cardI IN sz3 inside priv
          (fun i hi => ok i hi) opt low
        have yfree : ∀ j ∈ G.neighborFinset v, j ≠ u → ¬ G.Adj y j := fun j hj jne =>
          privatePart_private hy hj jne
        have yadj : ∀ j ∈ I, ¬ G.Adj y (g j) :=
          sixth (W := privatePart G v) tri cv (vi u hu).symm
            ((G.mem_neighborFinset _ _).mp (mem_erase.mp (privatePart_subset v u hy)).2).symm uI
            yfree IN (fun i hi => privatePart_subset v i) R
        obtain ⟨b, hb⟩ := three (G := G) (f := g) (I := I) tfree (le_of_eq cardI) m10
        have hne (i) (hi : i ∈ I) : i ≠ u := fun e => uI (by rw [e] at hi; exact hi)
        have pick' : ∀ i ∈ insert u I, Function.update g u y i ∈ branch G v i := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hiI
          · rw [Function.update_self]
            exact privatePart_subset v i hy
          · rw [Function.update_of_ne (hne i hiI)]
            exact fI i hiI
        have priv' : ∀ i ∈ insert u I, ∀ j ∈ insert u I, i ≠ j →
            ¬ G.Adj (Function.update g u y i) j := by
          intro i hi j hj ne
          rcases mem_insert.mp hi with rfl | hiI
          · rcases mem_insert.mp hj with rfl | hjI
            · exact (ne rfl).elim
            · rw [Function.update_self]
              exact yfree j (IN hjI) (fun e => ne e.symm)
          · rcases mem_insert.mp hj with rfl | hjI
            · rw [Function.update_of_ne (hne i hiI)]
              exact privN i hiI (g i) (ok i hiI) j hu (Ne.symm (hne i hiI))
            · rw [Function.update_of_ne (hne i hiI)]
              exact priv i hiI j hjI ne (g i) (ok i hiI)
        have proper' : ∀ i ∈ insert u I, ∀ j ∈ insert u I,
            b i = b j → ¬ G.Adj (Function.update g u y i) (Function.update g u y j) := by
          intro i hi j hj eq
          rcases mem_insert.mp hi with rfl | hiI
          · rcases mem_insert.mp hj with rfl | hjI
            · exact fun adj => G.loopless.irrefl _ adj
            · rw [Function.update_self, Function.update_of_ne (hne j hjI)]
              exact yadj j hjI
          · rcases mem_insert.mp hj with rfl | hjI
            · rw [Function.update_of_ne (hne i hiI), Function.update_self]
              exact fun adj => yadj i hiI adj.symm
            · rw [Function.update_of_ne (hne i hiI), Function.update_of_ne (hne j hjI)]
              exact hb i hiI j hjI eq
        exact paint_six (g' := Function.update g u y) tri cv (by omega)
          (insert_subset hu IN) (by rw [card_insert_of_notMem uI, cardI]) pick' priv' b proper'

/-! ### Triangle-free `7`-regular components -/

/-- **Triangle-free `7`-regular component.** A `7`-regular component with `Δ ≤ 7` and no triangle
is `79`-edge-colourable. -/
theorem seven_no_triangle_thm (hd : G.maxDegree ≤ 7)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = 7)
    (tri : NoTri C) : ∃ c : Sym2 V → Fin 79, Good G (localEdges C) c := by
  by_cases sq : NoSquare C
  · exact girth_component_thm hd (by decide) (by decide) (by decide) reg tri sq
  obtain ⟨v, cv, r, need, hr⟩ := square_demand sq reg
  rcases hr with low|⟨rlo, rlt, J0, ss, nj, deficit⟩
  · refine regular_root (P := ∅) (c := fun _ => (0 : Fin 79)) hd (by decide) (by decide)
      (by decide) reg cv (by simp) (by simp [star]) (by simp [Good]) ?_
    intro I sub ne
    obtain ⟨w, hw, h⟩ := need I sub ne
    exact ⟨w, hw, by simp; omega⟩
  by_cases h4 : r = 4
  · subst h4
    obtain ⟨P, c, near, ma, valid, save⟩ :=
      four_paint hd tri cv reg (by decide : 3 ≤ 79) ss nj deficit
    refine regular_root hd (by decide) (by decide) (by decide) reg cv near ma valid ?_
    intro S s hn
    obtain ⟨w, hw, hw'⟩ := need S s hn
    exact ⟨w, hw, by omega⟩
  obtain ⟨I, W, sub, num, sz, ins, priv⟩ := groups reg cv ss nj deficit rlo rlt
  obtain ⟨P, c, near, ma, valid, save⟩ := square_paint (k := 79) hd tri cv rlo (by decide : 2 ≤ 79)
    (by rcases (show r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 by omega) with h | h | h | h <;>
      subst h <;> decide)
    sub num sz ins priv
  refine regular_root hd (by decide) (by decide) (by decide) reg cv near ma valid ?_
  intro S s hn
  obtain ⟨w, hw, hw'⟩ := need S s hn
  exact ⟨w, hw, by omega⟩

/-- A graph of maximum degree at most `7` whose components are triangle-free has strong chromatic
index at most `79`. -/
theorem seven_triangle_free_thm (hd : G.maxDegree ≤ 7) (h : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 79 :=
  regular_reduction_thm hd (by decide) (by decide) fun C reg => seven_no_triangle_thm hd reg (h C)

/-- **Strong chromatic index at most 79**: every finite simple graph of maximum degree at most `7`
has strong chromatic index at most `79`. -/
theorem degree_seven_thm (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 7) : G.strongChromaticIndex ≤ 79 := by
  classical
  refine regular_reduction_thm hd (by decide) (by decide) ?_
  intro C reg
  by_cases tri : NoTri C
  · exact seven_no_triangle_thm hd reg tri
  obtain ⟨T, h⟩ := fan_exists_thm hd (by decide) reg tri
  exact triangle_component_thm h (Or.inr ⟨rfl, rfl⟩)

end Erdos149

end
