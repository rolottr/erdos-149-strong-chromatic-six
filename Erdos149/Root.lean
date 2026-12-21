module

public import Erdos149.Deficit

/-!
# Root (Erdős Problem #149)

`spokes` and `regular_root`: for a `d`-regular component with a root `v`, a precoloured
branch matching with the stated savings extends to the whole component.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {v : V} {P : Finset (Sym2 V)}

def spokes (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  (G.neighborFinset v).image fun w => s(v,w)

lemma spoke_iff {e : Sym2 V} : e ∈ spokes G v ↔ e ∈ G.edgeFinset ∧ v ∈ e := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact ⟨mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp hw),by simp⟩
  rintro ⟨he,hv⟩
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hv
  exact mem_image.mpr ⟨w,(G.mem_neighborFinset _ _).mpr (mem_edgeFinset.mp he),rfl⟩

theorem regular_root (hd : G.maxDegree ≤ d) (lo : 2 ≤ d) (room : (2*d-3)*d + 1 < k)
    (bound : (d-1)*(d-1) + (d-1)*d + 1 ≤ k)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d)
    (cv : G.connectedComponentMk v = C)
    (near : ∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x))
    (matchingP : ∀ x, (star P x).card ≤ 1) {c : Sym2 V → Fin k} (valid : Good G P c)
    (savings : ∀ J ⊆ G.neighborFinset v, J.Nonempty →
      ∃ w ∈ J, J.card + (P.image c).card ≤ 1 + P.card + (shared G v w).card) :
    ∃ b : Sym2 V → Fin k, Good G (localEdges C) b := by
  let R := spokes G v
  let E := localEdges C \ R
  have sub : E ⊆ localEdges C := sdiff_subset
  have glob : E ⊆ G.edgeFinset := fun _ h => (local_mem.mp (sub h)).1
  have miss : ∀ e ∈ E, v ∉ e := fun _ h hv => (mem_sdiff.mp h).2 (spoke_iff.mpr ⟨glob h,hv⟩)
  have rs : R ⊆ localEdges C := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact local_adj cv ((G.mem_neighborFinset _ _).mp hw)
  have inc : P ⊆ E := by
    intro e he
    obtain ⟨w,x,vw,xw,rfl⟩ := near e he
    obtain ⟨xv,hw⟩ := mem_erase.mp xw
    refine mem_sdiff.mpr ⟨local_adj ((ConnectedComponent.sound vw.symm.reachable).trans cv)
      ((G.mem_neighborFinset _ _).mp hw),?_⟩
    intro h
    exact (Sym2.mem_iff.mp (spoke_iff.mp h).2).elim vw.ne xv.symm
  have see : ∀ e ∈ R, P ⊆ blocked G E e := by
    intro e he f hf
    obtain ⟨u,x,vu,_,eq⟩ := near f hf
    have ve := (spoke_iff.mp he).2
    exact mem_blocked.mpr ⟨inc hf,fun h => miss _ (inc hf) (h.symm ▸ ve),
      fun h => (h v ve u (by rw [eq]; simp)).2 vu⟩
  have budget : ∀ S ⊆ R, S.Nonempty → ∃ e ∈ S,
      (blocked G E e).card + (P.image c).card + S.card ≤ k + P.card := by
    intro S ss ne
    let J := (G.neighborFinset v).filter fun w => s(v,w) ∈ S
    have sj : S ⊆ J.image (fun w => s(v,w)) := by
      intro e he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (ss he)
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,he⟩,rfl⟩
    have le := (card_le_card sj).trans card_image_le
    obtain ⟨w,hw,save⟩ := savings J (filter_subset _ _) (card_pos.mp ((card_pos.mpr ne).trans_le le))
    obtain ⟨wv,ws⟩ := mem_filter.mp hw
    have vw := (G.mem_neighborFinset _ _).mp wv
    have h := root_deficit hd glob miss vw (reg v cv)
      (reg w ((ConnectedComponent.sound vw.symm.reachable).trans cv))
    exact ⟨_,ws,by omega⟩
  have h := root_finish hd lo room glob (show Disjoint E R from sdiff_disjoint)
    (rooted cv sub miss) inc matchingP valid see budget
  rwa [show E ∪ R = localEdges C from sdiff_union_of_subset rs] at h
end Erdos149

end
