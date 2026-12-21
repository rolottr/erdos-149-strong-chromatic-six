module

public import Erdos149.Fan

/-!
# Reserve (Erdős Problem #149)

`reserve` and `private_fresh`: private neighbours in distinct branches.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

-- Choose private neighbours in distinct branches.
lemma reserve (hd : G.maxDegree ≤ d) (casesD : d = 6 ∨ d = 7)
    {I : Finset V} (sz : I.card = d-2) {W : V → Finset V}
    (size : ∀ i ∈ I, d-2 ≤ (W i).card) (dis : (I : Set V).PairwiseDisjoint W)
    (link : ∀ i ∈ I, ∀ y ∈ W i, G.Adj i y)
    (outsideI : ∀ i ∈ I, ∀ y ∈ W i, y ∉ I)
    (n : ℕ) (hn : n ≤ d-4) :
    ∃ J ⊆ I, J.card = n ∧ ∃ f, Picks G W J f := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,rfl,id,by simp [Picks]⟩
  | succ n ih =>
    obtain ⟨J,sub,jc,f,ok⟩ := ih (by omega)
    let B := J.biUnion (fun j => (G.neighborFinset (f j)).erase j)
    let U := (I \ J).biUnion W
    have ub : B.card ≤ n*(d-1) := by
      rw [← jc]
      apply card_biUnion_le_card_mul
      intro j hj
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (link j (sub hj) _ (ok.1 j hj)).symm),
        card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right ((G.degree_le_maxDegree _).trans hd) _
    have lb : (d-2-n)*(d-2) ≤ U.card := by
      have dis' : ((I \ J : Finset V) : Set V).PairwiseDisjoint W :=
        fun _ hi _ hj => dis (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
      unfold U
      rw [card_biUnion dis']
      have h := sum_le_sum (s := I \ J) (f := fun _ => d-2) (g := fun i => (W i).card)
        (fun i hi => size i (mem_sdiff.mp hi).1)
      rwa [sum_const,smul_eq_mul,card_sdiff_of_subset sub,sz,jc] at h
    have lt : n*(d-1) < (d-2-n)*(d-2) := by
      rcases casesD with rfl|rfl <;> omega
    obtain ⟨y,hy,free⟩ := exists_mem_notMem_of_card_lt_card (ub.trans_lt (lt.trans_le lb))
    obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
    obtain ⟨ii,ij⟩ := mem_sdiff.mp hi
    have safe : y ∉ bans G W J f i := by
      intro bad
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp bad
      have yj : y ≠ j := fun e => outsideI i ii y yi (e.symm ▸ sub hj)
      exact free (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨yj,(G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2⟩⟩)
    let g := Function.update f i y
    have keep (j) (hj : j ∈ J) : g j = f j := Function.update_of_ne (by rintro rfl; contradiction) _ _
    have gi : g i = y := Function.update_self _ _ _
    have far (j) (hj : j ∈ J) : ¬ G.Adj (g j) (g i) := by
      rw [keep j hj,gi]
      exact fun h => safe (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨yi,h⟩⟩)
    refine ⟨insert i J,insert_subset ii sub,by rw [card_insert_of_notMem ij,jc],g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rwa [gi]
      rw [keep j h]; exact ok.1 _ h
    intro j hj l hl
    rcases mem_insert.mp hj with rfl|h <;> rcases mem_insert.mp hl with rfl|t
    · exact G.loopless.irrefl _
    · exact fun a => far _ t a.symm
    · exact far _ h
    rw [keep j h,keep l t]
    exact ok.2 j h l t

lemma private_fresh (H : Fan C d T) (_ha : a ∈ T) (_hx : x ∈ outside G T a)
    {y : V} (hy : y ∈ fresh C T a x d) {j : V} (hj : j ∈ outside G T a) (xj : x ≠ j) :
    ¬ G.Adj y j := by
  intro adj
  have sub : residual C T a x ⊆ G.edgeFinset := sdiff_subset.trans rem_sub
  have miss : s(y,j) ∉ residual C T a x := by
    intro h
    obtain ⟨he,out⟩ := mem_sdiff.mp h
    exact out (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨xj.symm,hj⟩,mem_filter.mpr ⟨he,by simp⟩⟩)
  have h := star_miss H.hd sub adj miss
  rw [(mem_filter.mp hy).2] at h
  have := H.lo
  omega
end Erdos149

end
