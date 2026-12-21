module

public import Erdos149.Paint

/-!
# Girth (Erdős Problem #149)

`girth_component_thm` and `six_girth_thm`, the public theorems `Erdos149.girth_component`
and `Erdos149.six_girth` of `Solution.lean`: components of girth at least five are
`k`-edge-colourable when `(d-1)(d-1) + (d-1)d + 1 ≤ k`; at `d = 6`, `k = 56`.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ}

theorem girth_component_thm (hd : G.maxDegree ≤ d) (lo : 3 ≤ d) (room : (2*d-3)*d + 1 < k)
    (bound : (d-1)*(d-1) + (d-1)*d + 1 ≤ k)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d)
    (tri : NoTri C) (sq : NoSquare C) :
    ∃ b : Sym2 V → Fin k, Good G (localEdges C) b := by
  obtain ⟨v,cv⟩ : ∃ v, G.connectedComponentMk v = C := C.ind (fun u => ⟨u,rfl⟩)
  let I := G.neighborFinset v
  let W := branch G v
  have adj (i) (hi : i ∈ I) := (G.mem_neighborFinset _ _).mp hi
  have ci (i) (hi : i ∈ I) := (ConnectedComponent.sound (adj i hi).symm.reachable).trans cv
  have link (i x) (h : x ∈ W i) : G.Adj i x :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp h).2
  have size : I.card = d := reg _ cv
  have widths (i) (hi : i ∈ I) : (W i).card + 1 = I.card := by
    have h : (W i).card = d-1 := branch_size (adj i hi) (reg _ (ci i hi))
    omega
  have sp : Sparse G W I := by
    intro i hi j hj _ x hx
    apply card_le_one.mpr
    intro a ha b hb
    have jx : j ≠ x := fun e => tri v cv i j (adj i hi) (adj j hj) (e.symm ▸ link i x hx)
    exact sq j (ci j hj) x jx a b (link _ _ (mem_filter.mp ha).1) (mem_filter.mp ha).2
      (link _ _ (mem_filter.mp hb).1) (mem_filter.mp hb).2
  obtain ⟨f,hf⟩ := transversal sp widths (by omega) (by
    intro i hi x hx
    exact tri x ((ConnectedComponent.sound (link i x hx).symm.reachable).trans (ci i hi)))
  have priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj (f i) j := by
    intro i hi j hj ne h
    exact ne (sq v cv (f i) (mem_erase.mp (hf.1 i hi)).1.symm i j (adj i hi)
      (link _ _ (hf.1 i hi)).symm (adj j hj) h)
  let a : Fin k := ⟨0,by omega⟩
  obtain ⟨P,c,near,ma,ok,pn,pc⟩ := paint tri cv (Subset.refl I) hf.1 priv
    (fun _ => a) (fun i hi j hj _ => hf.2 i hi j hj)
  have one : (I.image (fun _ => a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hy
    rfl
  refine regular_root hd (by omega) room bound reg cv near ma ok ?_
  intro J sub ne
  obtain ⟨w,hw⟩ := ne
  have b : J.card ≤ I.card := card_le_card sub
  exact ⟨w,hw,by omega⟩

theorem six_girth_thm (hd : G.maxDegree ≤ 6)
    (h : ∀ C : G.ConnectedComponent, NoTri C ∧ NoSquare C) : G.strongChromaticIndex ≤ 56 :=
  regular_reduction_thm hd (by decide) (by decide) fun C reg =>
    girth_component_thm hd (by decide) (by decide) (by decide) reg (h C).1 (h C).2
end Erdos149

end
