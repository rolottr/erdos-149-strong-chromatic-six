module

public import Erdos149.Two
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Colour (Erdős Problem #149)

Degeneracy colouring of the selected branch vertices: `colour_extend`, `distinct_colour`,
`colour_deg`, `colour_gen` and `colour_tf14`.

* `colour_deg`: for `1 ≤ a`, the selected vertices `f i`, `i ∈ I`, are `a`-colourable when `|I| ≤ a`
  or `mass < a (a + 1)`.
* `colour_gen`: the same, with a third way out: `a ≥ 2`, `|I| ≤ a + 1` and no triangle among them.
* `colour_tf14`: with no triangle among them and `mass ≤ 14`, they are `3`-colourable.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V} {f : V → V}

omit [Fintype V] in
/-- **Extending by a light vertex.** A colouring of `I.erase i` with `a ≥ 1` colours extends to `I`
when `f i` has at most `a - 1` neighbours among the other selected vertices. -/
theorem colour_extend {a : ℕ} (ha : 1 ≤ a) {i : V} (hi : i ∈ I) (b : V → Fin a)
    (hb : ∀ x ∈ I.erase i, ∀ y ∈ I.erase i, b x = b y → ¬ G.Adj (f x) (f y))
    (low : hits G I f (f i) ≤ a - 1) :
    ∃ c : V → Fin a, ∀ x ∈ I, ∀ y ∈ I, c x = c y → ¬ G.Adj (f x) (f y) := by
  rw [hits_card] at low
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show ((I.filter fun x => G.Adj (f i) (f x)).image b).card < (univ : Finset (Fin a)).card by
      have h : ((I.filter fun x => G.Adj (f i) (f x)).image b).card ≤ a - 1 :=
        card_image_le.trans low
      have hc : (univ : Finset (Fin a)).card = a := by rw [Finset.card_univ,Fintype.card_fin]
      omega)
  refine ⟨Function.update b i t,?_⟩
  intro x hx y hy eq xy
  by_cases xi : x = i
  · subst x
    rw [Function.update_self,Function.update_of_ne (show y ≠ i by
      rintro rfl; exact xy.ne rfl)] at eq
    exact ht (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,xy⟩,eq.symm⟩)
  rw [Function.update_of_ne xi] at eq
  by_cases yi : y = i
  · subst y
    rw [Function.update_self] at eq
    exact ht (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,xy.symm⟩,eq⟩)
  rw [Function.update_of_ne yi] at eq
  exact hb x (mem_erase.mpr ⟨xi,hx⟩) y (mem_erase.mpr ⟨yi,hy⟩) eq xy

omit [Fintype V] [DecidableRel G.Adj] in
/-- **Distinct colours.** At most `a` selected vertices get distinct colours. -/
theorem distinct_colour {a : ℕ} (ha : 0 < a) (h : I.card ≤ a) :
    ∃ c : V → Fin a, ∀ x ∈ I, ∀ y ∈ I, c x = c y → ¬ G.Adj (f x) (f y) := by
  classical
  let e : V → Fin a := fun x => if hx : x ∈ I then Fin.castLE h (I.equivFin ⟨x,hx⟩) else ⟨0,ha⟩
  refine ⟨e,?_⟩
  intro x hx y hy eq xy
  have : x = y := by
    have ex : e x = Fin.castLE h (I.equivFin ⟨x,hx⟩) := by simp [e,hx]
    have ey : e y = Fin.castLE h (I.equivFin ⟨y,hy⟩) := by simp [e,hy]
    rw [ex,ey] at eq
    have h2 := I.equivFin.injective (Fin.castLE_injective h eq)
    exact congrArg Subtype.val h2
  subst this
  exact G.loopless.irrefl _ xy

omit [Fintype V] in
/-- **Degeneracy colouring.** With `1 ≤ a`, the selected vertices are `a`-colourable when `|I| ≤ a`
or `mass < a (a + 1)`. -/
theorem colour_deg {a : ℕ} (ha : 1 ≤ a) (h : I.card ≤ a ∨ mass G I f < a*(a+1)) :
    ∃ c : V → Fin a, ∀ x ∈ I, ∀ y ∈ I, c x = c y → ¬ G.Adj (f x) (f y) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases low : ∃ i ∈ I, hits G I f (f i) ≤ a-1
    · obtain ⟨i,hi,hl⟩ := low
      have sub := erase_subset i I
      have h' : (I.erase i).card ≤ a ∨ mass G (I.erase i) f < a*(a+1) := by
        rcases h with hc | hm
        · exact Or.inl ((card_le_card sub).trans hc)
        · exact Or.inr (lt_of_le_of_lt (mass_mono sub) hm)
      obtain ⟨b,hb⟩ := ih _ (erase_ssubset hi) h'
      exact colour_extend ha hi b hb hl
    · push Not at low
      have all : ∀ i ∈ I, a ≤ hits G I f (f i) := fun i hi => by
        have := low i hi
        omega
      rcases h with hc | hm
      · exact distinct_colour (by omega) hc
      · have big : a * I.card ≤ mass G I f := by
          rw [Finset.card_eq_sum_ones,Finset.mul_sum]
          exact sum_le_sum fun i hi => by simpa using all i hi
        have hca : I.card < a + 1 := (Nat.mul_lt_mul_left ha).mp (lt_of_le_of_lt big hm)
        exact distinct_colour (by omega) (by omega)

omit [Fintype V] in
/-- **Degeneracy colouring with a third way out.** With `1 ≤ a`, the selected vertices are
`a`-colourable when `|I| ≤ a`, or `mass < a (a + 1)`, or (`2 ≤ a`, `|I| ≤ a + 1` and no triangle
among them). -/
theorem colour_gen {a : ℕ} (ha : 1 ≤ a)
    (tri : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
      G.Adj (f x) (f y) → G.Adj (f x) (f z) → ¬ G.Adj (f y) (f z))
    (h : I.card ≤ a ∨ mass G I f < a*(a+1) ∨ (2 ≤ a ∧ I.card ≤ a+1)) :
    ∃ c : V → Fin a, ∀ x ∈ I, ∀ y ∈ I, c x = c y → ¬ G.Adj (f x) (f y) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases low : ∃ i ∈ I, hits G I f (f i) ≤ a-1
    · obtain ⟨i,hi,hl⟩ := low
      have sub := erase_subset i I
      have h' : (I.erase i).card ≤ a ∨ mass G (I.erase i) f < a*(a+1) ∨
          (2 ≤ a ∧ (I.erase i).card ≤ a+1) := by
        rcases h with hc | hm | hp
        · exact Or.inl ((card_le_card sub).trans hc)
        · exact Or.inr (Or.inl (lt_of_le_of_lt (mass_mono sub) hm))
        · exact Or.inr (Or.inr ⟨hp.1,(card_le_card sub).trans hp.2⟩)
      obtain ⟨b,hb⟩ := ih _ (erase_ssubset hi)
        (fun x hx y hy z hz => tri x (sub hx) y (sub hy) z (sub hz)) h'
      exact colour_extend ha hi b hb hl
    · push Not at low
      have all : ∀ i ∈ I, a ≤ hits G I f (f i) := fun i hi => by
        have := low i hi
        omega
      rcases h with hc | hm | hp
      · exact distinct_colour (by omega) hc
      · exact colour_deg ha (Or.inr hm)
      · obtain ⟨h2,hc⟩ := hp
        by_cases hca : I.card ≤ a
        · exact distinct_colour (by omega) hca
        have hcard : I.card = a + 1 := by omega
        -- every selected vertex is adjacent to every other one
        have adj_all : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → G.Adj (f i) (f j) := by
          intro i hi j hj ne
          have filt : I.filter (fun x => G.Adj (f i) (f x)) = I.erase i := by
            apply eq_of_subset_of_card_le
            · intro x hx
              obtain ⟨hxi,hadj⟩ := mem_filter.mp hx
              refine mem_erase.mpr ⟨?_,hxi⟩
              intro e
              subst e
              exact G.loopless.irrefl _ hadj
            · rw [card_erase_of_mem hi]
              have := all i hi
              rw [hits_card] at this
              omega
          have hj' : j ∈ I.filter (fun x => G.Adj (f i) (f x)) := by
            rw [filt]; exact mem_erase.mpr ⟨Ne.symm ne, hj⟩
          exact (mem_filter.mp hj').2
        obtain ⟨T,hT,hc3⟩ := exists_subset_card_eq (show 3 ≤ I.card by omega)
        obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc3
        have hx : x ∈ I := hT (by simp)
        have hy : y ∈ I := hT (by simp)
        have hz : z ∈ I := hT (by simp)
        exact absurd (adj_all y hy z hz hyz)
          (tri x hx y hy z hz (adj_all x hx y hy hxy) (adj_all x hx z hz hxz))

omit [Fintype V] in
/-- **Three colours from few edges.** With no triangle among the selected vertices and `mass ≤ 14`,
they are `3`-colourable. Triangle-freeness is needed: `K4` has `mass = 12`. -/
theorem colour_tf14
    (tri : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
      G.Adj (f x) (f y) → G.Adj (f x) (f z) → ¬ G.Adj (f y) (f z))
    (small : mass G I f ≤ 14) :
    ∃ c : V → Fin 3, ∀ x ∈ I, ∀ y ∈ I, c x = c y → ¬ G.Adj (f x) (f y) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases low : ∃ i ∈ I, hits G I f (f i) ≤ 2
    · obtain ⟨i,hi,hl⟩ := low
      have sub := erase_subset i I
      obtain ⟨b,hb⟩ := ih _ (erase_ssubset hi)
        (fun x hx y hy z hz => tri x (sub hx) y (sub hy) z (sub hz))
        (le_trans (mass_mono sub) small)
      exact colour_extend (by decide) hi b hb (by omega)
    · push Not at low
      rcases I.eq_empty_or_nonempty with h | ⟨i,hi⟩
      · exact ⟨fun _ => 0,by simp [h]⟩
      have hb : ∀ j ∈ I, 3 ≤ hits G I f (f j) := fun j hj => by have := low j hj; omega
      have big : 3 * I.card ≤ mass G I f := by
        rw [Finset.card_eq_sum_ones,Finset.mul_sum]
        exact sum_le_sum fun j hj => by simpa using hb j hj
      have : I.card ≤ 4 := by omega
      obtain ⟨b,hb⟩ := two (G := G) (f := f) (I := I) tri (Or.inl this)
      let e : V → Fin 3 := fun x => if b x then 0 else 1
      refine ⟨e,?_⟩
      intro x hx y hy hxy
      apply hb x hx y hy
      have hv : (if b x then (0 : Fin 3) else 1) = (if b y then (0 : Fin 3) else 1) := hxy
      by_cases cx : b x <;> by_cases cy : b y <;> simp [cx, cy] at hv ⊢
end Erdos149

end
