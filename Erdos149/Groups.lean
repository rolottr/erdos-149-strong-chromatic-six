module

public import Erdos149.Exchange

/-!
# Groups (Erdős Problem #149)

`demand` and `groups`: the Hall-type demand of the shared-neighbour deficits, and private
branch subsets of size at least `r - 1`.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d r : ℕ} {v : V} {J : Finset V}

lemma demand {I : Finset V} (q : V → ℕ) :
    ∃ r : ℕ, (∀ J ⊆ I, J.Nonempty → ∃ w ∈ J, J.card ≤ r + q w) ∧
      (r ≤ 1 ∨ (2 ≤ r ∧ ∃ J ⊆ I, J.Nonempty ∧ ∀ w ∈ J, r + q w ≤ J.card)) := by
  classical
  let F := (range (I.card+2)).filter fun n => n ≤ 1 ∨
    ∃ J ⊆ I, J.Nonempty ∧ ∀ w ∈ J, n + q w ≤ J.card
  have ne : F.Nonempty := ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl le_rfl⟩⟩
  let r := F.max' ne
  have hr : r ∈ F := max'_mem _ _
  refine ⟨r,?_,?_⟩
  · intro J ss h
    by_contra fail
    push Not at fail
    obtain ⟨w,hw⟩ := h
    have := fail w hw
    have := card_le_card ss
    have nxt : r + 1 ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),
      Or.inr ⟨J,ss,⟨w,hw⟩,fun i hi => by have := fail i hi; omega⟩⟩
    exact (Nat.not_succ_le_self r) (le_max' _ _ nxt)
  · by_cases h : r ≤ 1
    · exact Or.inl h
    exact Or.inr ⟨by omega,(mem_filter.mp hr).2.resolve_left h⟩

lemma groups (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d)
    (cv : G.connectedComponentMk v = C)
    (ss : J ⊆ G.neighborFinset v) (nj : J.Nonempty)
    (deficit : ∀ w ∈ J, r + (shared G v w).card ≤ J.card)
    (large : 2 ≤ r) (lt : r < d) :
    ∃ (I : Finset V) (W : V → Finset V), I ⊆ G.neighborFinset v ∧
      I.card = r+1 ∧ (∀ i ∈ I, r-1 ≤ (W i).card) ∧
      (∀ i ∈ I, W i ⊆ branch G v i) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ¬ G.Adj x j := by
  have size : (G.neighborFinset v).card = d := reg v cv
  have le : J.card ≤ d := (card_le_card ss).trans size.le
  have width (i) (hi : i ∈ G.neighborFinset v) : (branch G v i).card = d-1 := by
    have vi := (G.mem_neighborFinset _ _).mp hi
    exact branch_size vi (reg i ((ConnectedComponent.sound vi.symm.reachable).trans cv))
  have witness (i j x) (hj : j ∈ G.neighborFinset v) (ij : i ≠ j)
      (hx : x ∈ branch G v i) (xj : G.Adj x j) : x ∈ shared G v i :=
    mem_filter.mpr ⟨hx,j,mem_erase.mpr ⟨ij.symm,hj⟩,xj⟩
  by_cases eq : J.card = r
  · obtain ⟨u,hu,uj⟩ := exists_mem_notMem_of_card_lt_card
      (show J.card < (G.neighborFinset v).card by omega)
    have inc := insert_subset hu ss
    refine ⟨insert u J,branch G v,inc,by rw [card_insert_of_notMem uj,eq],
      fun i hi => by rw [width i (inc hi)]; omega,fun _ _ => Subset.refl _,?_⟩
    intro i hi j hj ne x hx xj
    have clear (a) (ha : a ∈ J) (h : x ∈ shared G v a) : False := by
      have := deficit a ha
      have := card_pos.mpr (show (shared G v a).Nonempty from ⟨x,h⟩)
      omega
    by_cases h : i ∈ J
    · exact clear i h (witness i j x (inc hj) ne hx xj)
    have iu := (mem_insert.mp hi).resolve_right h
    have jj := (mem_insert.mp hj).resolve_left (fun ju => ne (iu.trans ju.symm))
    exact clear j jj (witness j i x (inc hi) ne.symm
      (mem_erase.mpr ⟨(mem_erase.mp hx).1,(G.mem_neighborFinset _ _).mpr xj.symm⟩)
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hx).2).symm)
  obtain ⟨w,hw⟩ := nj
  have := deficit w hw
  obtain ⟨I,ij,sz⟩ := exists_subset_card_eq (show r+1 ≤ J.card by omega)
  refine ⟨I,fun i => branch G v i \ shared G v i,ij.trans ss,sz,?_,fun _ _ => sdiff_subset,?_⟩
  · intro i hi
    rw [card_sdiff_of_subset (show shared G v i ⊆ branch G v i from filter_subset _ _),
      width i (ss (ij hi))]
    have := deficit i (ij hi)
    omega
  intro i hi j hj ne x hx xj
  exact (mem_sdiff.mp hx).2 (witness i j x (ss (ij hj)) ne (mem_sdiff.mp hx).1 xj)
end Erdos149

end
