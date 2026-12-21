module

public import Erdos149.Girth

/-!
# Two (Erdős Problem #149)

`hits`, `mass`, and `two`: a triangle-free graph on `I` is 2-colourable when `|I| ≤ 4` or
its mass is below `10`.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset V} {f : V → V}

def hits (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (f : V → V) (x : V) :=
  ∑ j ∈ I, if G.Adj x (f j) then 1 else 0

def mass (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (f : V → V) :=
  ∑ i ∈ I, hits G I f (f i)

omit [Fintype V] [DecidableEq V] in
lemma hits_card (x : V) : hits G I f x = (I.filter fun j => G.Adj x (f j)).card := by
  simp [hits,← sum_filter]

omit [Fintype V] [DecidableEq V] in
lemma mass_mono {J : Finset V} (sub : J ⊆ I) : mass G J f ≤ mass G I f := by
  apply le_trans _ (sum_le_sum_of_subset sub : ∑ i ∈ J, hits G I f (f i) ≤ mass G I f)
  exact sum_le_sum fun i _ => sum_le_sum_of_subset sub

omit [Fintype V] in
theorem two (tri : ∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I,
      G.Adj (f i) (f j) → G.Adj (f i) (f l) → ¬ G.Adj (f j) (f l))
    (small : I.card ≤ 4 ∨ mass G I f < 10) :
    ∃ b : V → Bool, ∀ i ∈ I, ∀ j ∈ I, b i = b j → ¬ G.Adj (f i) (f j) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases low : ∃ i ∈ I, hits G I f (f i) ≤ 1
    · obtain ⟨i,hi,h⟩ := low
      have sub := erase_subset i I
      obtain ⟨b,hb⟩ := ih _ (erase_ssubset hi)
        (fun a ha j hj l hl => tri a (sub ha) j (sub hj) l (sub hl))
        (small.imp (fun t => (card_le_card sub).trans t) (fun t => lt_of_le_of_lt (mass_mono sub) t))
      rw [hits_card] at h
      have next : ∃ a : Bool, ∀ j ∈ I, G.Adj (f i) (f j) → a ≠ b j := by
        by_cases ex : ∃ j ∈ I, G.Adj (f i) (f j)
        · obtain ⟨j,hj,ij⟩ := ex
          refine ⟨!b j,?_⟩
          intro l hl il
          have jl := card_le_one.mp h j (mem_filter.mpr ⟨hj,ij⟩) l (mem_filter.mpr ⟨hl,il⟩)
          subst l; simp
        exact ⟨false,fun j hj ij => (ex ⟨j,hj,ij⟩).elim⟩
      obtain ⟨a,ha⟩ := next
      refine ⟨Function.update b i a,?_⟩
      intro x hx y hy eq xy
      by_cases xi : x = i
      · subst x
        rw [Function.update_self,Function.update_of_ne (show y ≠ i by
          rintro rfl; exact xy.ne rfl)] at eq
        exact ha y hy xy eq
      rw [Function.update_of_ne xi] at eq
      by_cases yi : y = i
      · subst y
        rw [Function.update_self] at eq
        exact ha x hx xy.symm eq.symm
      rw [Function.update_of_ne yi] at eq
      exact hb x (mem_erase.mpr ⟨xi,hx⟩) y (mem_erase.mpr ⟨yi,hy⟩) eq xy
    push Not at low
    have n : I.card ≤ 4 := by
      rcases small with t|t
      · exact t
      have le : ∑ _i ∈ I, 2 ≤ mass G I f := sum_le_sum fun i hi => low i hi
      simp only [sum_const,smul_eq_mul] at le
      omega
    rcases I.eq_empty_or_nonempty with h|⟨i,hi⟩
    · exact ⟨fun _ => false,by simp [h]⟩
    let N := I.filter fun j => G.Adj (f i) (f j)
    have big : 1 < N.card := by simpa only [hits_card] using low i hi
    have inc : N ⊆ I.erase i := by
      intro j hj
      obtain ⟨ji,ij⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨fun e => ij.ne (congrArg f e.symm),ji⟩
    have few : ((I.erase i) \ N).card ≤ 1 := by
      rw [card_sdiff_of_subset inc,card_erase_of_mem hi]; omega
    refine ⟨fun j => decide (j ∈ N),?_⟩
    intro x hx y hy eq xy
    have same : x ∈ N ↔ y ∈ N := by simpa using eq
    by_cases xn : x ∈ N
    · exact tri i hi x hx y hy (mem_filter.mp xn).2 (mem_filter.mp (same.mp xn)).2 xy
    have yn := mt same.mpr xn
    have xi : x ≠ i := by rintro rfl; exact yn (mem_filter.mpr ⟨hy,xy⟩)
    have yi : y ≠ i := by rintro rfl; exact xn (mem_filter.mpr ⟨hx,xy.symm⟩)
    exact xy.ne (congrArg f (card_le_one.mp few x
      (mem_sdiff.mpr ⟨mem_erase.mpr ⟨xi,hx⟩,xn⟩) y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨yi,hy⟩,yn⟩)))
end Erdos149

end
