module

public import Erdos149.Two
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exchange (Erdős Problem #149)

`optimum` and `few_edges`: a selection minimising the induced mass, and the bound
`m * mass ≤ |I| (d - 1)` on it.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I J : Finset V} {f : V → V} {W : V → Finset V} {m d : ℕ}

omit [Fintype V] in
lemma mass_erase {i : V} (hi : i ∈ I) :
    mass G I f = mass G (I.erase i) f + 2 * hits G (I.erase i) f (f i) := by
  let S := I.erase i
  have step (x) : hits G I f x = hits G S f x + (if G.Adj x (f i) then 1 else 0) := by
    exact (sum_erase_add _ (fun j => if G.Adj x (f j) then 1 else 0) hi).symm
  have swap : (∑ j ∈ S, if G.Adj (f j) (f i) then 1 else 0) = hits G S f (f i) := by
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj (f j) (f i)
    · rw [ite_eq_left h,ite_eq_left h.symm]
    rw [ite_eq_right h,ite_eq_right (mt Adj.symm h)]
  unfold mass
  rw [← sum_erase_add _ _ hi]
  simp only [step,sum_add_distrib,ite_eq_right (G.loopless.irrefl (f i)),Nat.add_zero]
  rw [swap]
  change (mass G S f + hits G S f (f i)) + hits G S f (f i) = mass G S f + 2 * hits G S f (f i)
  omega

lemma optimum (avail : ∀ i ∈ I, (W i).Nonempty) :
    ∃ f : V → V, (∀ i ∈ I, f i ∈ W i) ∧
      ∀ i ∈ I, ∀ x ∈ W i, hits G I f (f i) ≤ hits G I f x := by
  classical
  have ex (i) : ∃ x, i ∈ I → x ∈ W i := by
    by_cases h : i ∈ I
    · obtain ⟨x,hx⟩ := avail i h
      exact ⟨x,fun _ => hx⟩
    exact ⟨i,fun a => (h a).elim⟩
  choose a ha using ex
  let F := (univ : Finset (V → V)).filter fun f => ∀ i ∈ I, f i ∈ W i
  obtain ⟨f,hf,best⟩ := exists_min_image F (mass G I)
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have ok := (mem_filter.mp hf).2
  refine ⟨f,ok,?_⟩
  intro i hi x hx
  let g := Function.update f i x
  have same (j) (hj : j ∈ I.erase i) : g j = f j := Function.update_of_ne (mem_erase.mp hj).1 _ _
  have gi : g i = x := Function.update_self _ _ _
  have gb := best g (mem_filter.mpr ⟨mem_univ _,by
    intro j hj
    by_cases ji : j = i
    · subst j; rwa [gi]
    rw [same _ (mem_erase.mpr ⟨ji,hj⟩)]
    exact ok _ hj⟩)
  have he (y) : hits G (I.erase i) g y = hits G (I.erase i) f y := by
    apply sum_congr rfl
    intro j hj
    rw [same j hj]
  have me : mass G (I.erase i) g = mass G (I.erase i) f := by
    apply sum_congr rfl
    intro j hj
    rw [same j hj,he]
  rw [mass_erase hi,mass_erase (f := g) hi,me,he,gi] at gb
  have c : hits G I f (f i) = hits G (I.erase i) f (f i) := by
    unfold hits
    rw [← sum_erase_add _ _ hi]
    simp
  rw [c]
  exact le_trans (show hits G (I.erase i) f (f i) ≤ hits G (I.erase i) f x by omega)
    (sum_le_sum_of_subset (erase_subset _ _))

theorem few_edges {v : V} (hd : G.maxDegree ≤ d) (_sub : I ⊆ G.neighborFinset v)
    (size : ∀ i ∈ I, m ≤ (W i).card) (pos : 0 < m)
    (inside : ∀ i ∈ I, W i ⊆ branch G v i)
    (priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ¬ G.Adj x j)
    (tri : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) :
    ∃ f : V → V, (∀ i ∈ I, f i ∈ W i) ∧ m * mass G I f ≤ I.card * (d-1) := by
  obtain ⟨f,ok,best⟩ := optimum (G := G) (fun i hi => card_pos.mp (pos.trans_le (size i hi)))
  refine ⟨f,ok,?_⟩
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
      exact mem_erase.mpr ⟨fun e => tri i hi j hj (e ▸ link i hi x xi),(G.mem_neighborFinset _ _).mpr h.symm⟩
    apply (card_le_card incl).trans
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (link j hj _ (ok j hj)).symm),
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
end Erdos149

end
