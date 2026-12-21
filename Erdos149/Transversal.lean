module

public import Erdos149.Root

/-!
# Transversal (Erdős Problem #149)

`Picks`, `bans`, `Sparse`, and the independent-transversal theorem `transversal` for
sparse families of `|I| - 1` sized parts.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I J : Finset V} {W : V → Finset V} {f : V → V} {z : V}

def Picks (G : SimpleGraph V) (W : V → Finset V) (I : Finset V) (f : V → V) : Prop :=
  (∀ i ∈ I, f i ∈ W i) ∧ (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj (f i) (f j))

def bans (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → Finset V)
    (I : Finset V) (f : V → V) (z : V) :=
  I.biUnion fun i => (W z).filter (G.Adj (f i))

def Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → Finset V) (I : Finset V) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ((W j).filter (G.Adj x)).card ≤ 1

lemma bans_le (sp : Sparse G W I) (sub : J ⊆ I) (hz : z ∈ I) (out : z ∉ J)
    (ok : Picks G W J f) : (bans G W J f z).card ≤ J.card := by
  simpa only [Nat.mul_one,bans] using card_biUnion_le_card_mul J
    (fun i => (W z).filter (G.Adj (f i))) 1
    (fun i hi => sp i (sub hi) z hz (by rintro rfl; contradiction) _ (ok.1 i hi))

lemma add_pick (ok : Picks G W J f) (out : z ∉ J)
    (room : (bans G W J f z).card < (W z).card) :
    ∃ g, Picks G W (insert z J) g ∧ ∀ i ∈ J, g i = f i := by
  obtain ⟨x,hx,free⟩ := exists_mem_notMem_of_card_lt_card room
  let g := Function.update f z x
  have stay : ∀ i ∈ J, g i = f i := fun i hi =>
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have gz : g z = x := Function.update_self _ _ _
  have good : ∀ i ∈ J, ¬ G.Adj (g i) (g z) := by
    intro i hi
    rw [stay i hi,gz]
    exact fun h => free (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,h⟩⟩)
  refine ⟨g,⟨?_,?_⟩,stay⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|a
    · rwa [gz]
    rw [stay i a]
    exact ok.1 _ a
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
  · exact G.loopless.irrefl _
  · exact fun h => good j b h.symm
  · exact good i a
  rw [stay i a,stay j b]
  exact ok.2 i a j b

theorem finish_picks (sp : Sparse G W I) (size : ∀ i ∈ I, (W i).card + 1 = I.card)
    (hz : z ∈ I) (sub : J ⊆ I) (out : z ∉ J)
    (ok : Picks G W J f) (save : (bans G W J f z).card < J.card) :
    ∃ g, Picks G W I g := by
  suffices more : ∀ S ⊆ I.erase z, J ⊆ S →
      ∃ g, Picks G W S g ∧ (bans G W S g z).card < S.card by
    obtain ⟨g,og,bg⟩ := more _ (Subset.refl _) (by
      intro i hi
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,sub hi⟩)
    rw [card_erase_of_mem hz] at bg
    have := size z hz
    obtain ⟨a,ha,_⟩ := add_pick og (notMem_erase z I) (by omega)
    rw [insert_erase hz] at ha
    exact ⟨a,ha⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro ss js
    by_cases sj : S ⊆ J
    · rw [Subset.antisymm sj js]
      exact ⟨f,ok,save⟩
    obtain ⟨i,hi,nj⟩ := not_subset.mp sj
    obtain ⟨iz,ii⟩ := mem_erase.mp (ss hi)
    obtain ⟨g,og,bg⟩ := ih _ (erase_ssubset hi) ((erase_subset _ _).trans ss)
      (fun a ha => mem_erase.mpr ⟨by rintro rfl; contradiction,js ha⟩)
    have h := bans_le sp ((erase_subset i S).trans (ss.trans (erase_subset _ _))) ii
      (notMem_erase _ _) og
    have n := card_le_card ss
    rw [card_erase_of_mem hz] at n
    have si := size i ii
    have lt := card_lt_card (erase_ssubset hi)
    obtain ⟨a,ha,keep⟩ := add_pick og (notMem_erase i S) (by omega)
    have ai := ha.1 i (mem_insert_self _ _)
    rw [insert_erase hi] at ha
    refine ⟨a,ha,?_⟩
    have incl : bans G W S a z ⊆ (W z).filter (G.Adj (a i)) ∪ bans G W (S.erase i) g z := by
      intro x hx
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      by_cases ji : j = i
      · subst j; exact mem_union_left _ hx
      have j' := mem_erase.mpr ⟨ji,hj⟩
      rw [keep j j'] at hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,j',hx⟩)
    have b := (card_le_card incl).trans (card_union_le _ _)
    have := sp i ii z hz iz _ ai
    omega

theorem transversal (sp : Sparse G W I) (size : ∀ i ∈ I, (W i).card + 1 = I.card)
    (many : 3 ≤ I.card)
    (tri : ∀ z ∈ I, ∀ a ∈ W z, ∀ x y, G.Adj a x → G.Adj a y → ¬ G.Adj x y) :
    ∃ g, Picks G W I g := by
  by_cases full : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ∃ y ∈ W j, G.Adj x y
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < I.card by omega)
    have nz := size z hz
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (W z).card by omega)
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < (I.erase z).card by
      rw [card_erase_of_mem hz]; omega)
    obtain ⟨iz,ii⟩ := mem_erase.mp hi
    obtain ⟨jz,ji⟩ := mem_erase.mp hj
    obtain ⟨x,hx,ax⟩ := full z hz i ii iz.symm a ha
    obtain ⟨y,hy,ay⟩ := full z hz j ji jz.symm a ha
    let f := fun t => if t = i then x else y
    have fi : f i = x := ite_eq_left rfl
    have fj : f j = y := ite_eq_right ij.symm
    have xy := tri z hz a ha x y ax ay
    have ok : Picks G W {i,j} f := by
      constructor
      · intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl
        · rw [fi]; exact hx
        · rw [fj]; exact hy
      intro t ht u hu
      simp only [mem_insert,mem_singleton] at ht hu
      rcases ht with rfl|rfl <;> rcases hu with rfl|rfl <;> simp only [fi,fj]
      all_goals first | exact G.loopless.irrefl _ | exact xy | exact fun h => xy h.symm
    refine finish_picks sp size hz (insert_subset ii (singleton_subset_iff.mpr ji)) (by simp [iz.symm,jz.symm]) ok ?_
    have small : bans G W {i,j} f z ⊆ {a} := by
      intro b hb
      obtain ⟨t,ht,bt⟩ := mem_biUnion.mp hb
      have ti : t ∈ I.erase z := by
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl <;> assumption
      have at' : G.Adj (f t) a := by
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl
        · rw [fi]; exact ax.symm
        · rw [fj]; exact ay.symm
      exact mem_singleton.mpr (card_le_one.mp
        (sp t (mem_erase.mp ti).2 z hz (mem_erase.mp ti).1 _ (ok.1 _ ht))
          b bt a (mem_filter.mpr ⟨ha,at'⟩))
    exact lt_of_le_of_lt (card_le_card small) (by rw [card_singleton,card_pair_eq_two_iff.mpr ij]; decide)
  push Not at full
  obtain ⟨i,ii,z,hz,iz,x,hx,free⟩ := full
  have ok : Picks G W {i} (fun _ => x) := by simp [Picks,hx]
  refine finish_picks sp size hz (by simp [ii]) (by simp [iz.symm]) ok ?_
  have empty : bans G W {i} (fun _ => x) z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hb
    exact free b (mem_filter.mp h).1 (mem_filter.mp h).2
  simp [empty]
end Erdos149

end
