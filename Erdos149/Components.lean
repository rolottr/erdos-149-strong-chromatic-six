module

public import Erdos149.Finish
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Components (Erdős Problem #149)

`localEdges` of a connected component, `all_components`, and `regular_reduction_thm`, the
public theorem `Erdos149.regular_reduction` of `Solution.lean`: when `(2d - 3)d < k`, it
suffices to colour every `d`-regular component.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d k : ℕ}

noncomputable def localEdges (C : G.ConnectedComponent) :=
  G.edgeFinset.filter fun e => ∀ x ∈ e, G.connectedComponentMk x = C

lemma local_mem {C : G.ConnectedComponent} {e : Sym2 V} :
    e ∈ localEdges C ↔ e ∈ G.edgeFinset ∧ ∀ x ∈ e, G.connectedComponentMk x = C :=
  mem_filter

lemma local_adj {C : G.ConnectedComponent} {x y : V} (cx : G.connectedComponentMk x = C)
    (xy : G.Adj x y) : s(x,y) ∈ localEdges C := by
  refine local_mem.mpr ⟨mem_edgeFinset.mpr xy,?_⟩
  intro u hu
  rcases Sym2.mem_iff.mp hu with rfl|rfl
  · exact cx
  exact (ConnectedComponent.sound xy.reachable).symm.trans cx

lemma local_total {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ C : G.ConnectedComponent, e ∈ localEdges C := by
  induction e using Sym2.ind with
  | _ x y => exact ⟨_,local_adj rfl (mem_edgeFinset.mp he)⟩

lemma all_components (local_ok : ∀ C : G.ConnectedComponent,
    ∃ c : Sym2 V → Fin k, Good G (localEdges C) c) : G.strongChromaticIndex ≤ k := by
  choose c hc using local_ok
  let col := fun e : G.edgeSet => c (local_total (G := G) (mem_edgeFinset.mpr e.property)).choose e.val
  apply Nat.sInf_le
  refine ⟨col,?_⟩
  intro e f ne eq
  have he := (local_total (G := G) (mem_edgeFinset.mpr e.property)).choose_spec
  have hf := (local_total (G := G) (mem_edgeFinset.mpr f.property)).choose_spec
  unfold col at eq
  generalize (local_total (G := G) (mem_edgeFinset.mpr e.property)).choose = A at he eq
  generalize (local_total (G := G) (mem_edgeFinset.mpr f.property)).choose = B at hf eq
  by_cases same : A = B
  · subst B
    exact hc A _ he _ hf (fun h => ne (Subtype.ext h)) eq
  intro x hx y hy
  have diff : G.connectedComponentMk x ≠ G.connectedComponentMk y := by
    rw [(local_mem.mp he).2 x hx,(local_mem.mp hf).2 y hy]
    exact same
  exact ⟨fun h => diff (congrArg _ h),fun h => diff (ConnectedComponent.sound h.reachable)⟩

omit [DecidableEq V] in
lemma regular_closed {T : Set V} (reg : RegularSet G d T) {x y : V}
    (hx : x ∈ T) (eq : G.connectedComponentMk x = G.connectedComponentMk y) : y ∈ T := by
  have h := (G.reachable_iff_reflTransGen _ _).mp (ConnectedComponent.exact eq)
  clear eq
  induction h with
  | refl => exact hx
  | tail _ adj ih => exact reg.2.2 _ ih _ adj

lemma rooted {C : G.ConnectedComponent} {v : V} (cv : G.connectedComponentMk v = C)
    {E P : Finset (Sym2 V)} (sub : E ⊆ localEdges C) (miss : ∀ e ∈ E, v ∉ e) :
    ∀ T, RegularSet G d T → ∃ x ∈ T, ∀ e ∈ E, x ∈ e → e ∈ P := by
  intro T reg
  by_cases vt : v ∈ T
  · exact ⟨v,vt,fun e he ve => (miss e he ve).elim⟩
  obtain ⟨x,hx⟩ := reg.1
  refine ⟨x,hx,?_⟩
  intro e he xe
  exact (vt (regular_closed reg hx (((local_mem.mp (sub he)).2 x xe).trans cv.symm))).elim

theorem regular_reduction_thm (hd : G.maxDegree ≤ d) (lo : 2 ≤ d) (room : (2*d-3)*d < k)
    (solve : ∀ C : G.ConnectedComponent, (∀ x, G.connectedComponentMk x = C → G.degree x = d) →
      ∃ c : Sym2 V → Fin k, Good G (localEdges C) c) : G.strongChromaticIndex ≤ k := by
  apply all_components
  intro C
  by_cases h : ∀ x, G.connectedComponentMk x = C → G.degree x = d
  · exact solve C h
  have roots : ∀ T, RegularSet G d T → ∃ x ∈ T, ∀ e ∈ localEdges C, x ∈ e → e ∈ (∅ : Finset (Sym2 V)) := by
    intro T ht
    obtain ⟨x,hx⟩ := ht.1
    refine ⟨x,hx,?_⟩
    intro e he xe
    have cx := (local_mem.mp he).2 x xe
    exact (h fun y cy => ht.2.1 y (regular_closed ht hx (cx.trans cy.symm))).elim
  obtain ⟨b,hb,_⟩ := order_extend (m := 0) (c := fun _ => (⟨0,by omega⟩ : Fin k))
    hd lo room (fun _ he => (local_mem.mp he).1) roots (empty_subset _) (by simp [star]) (by simp [Good])
  exact ⟨b,hb⟩
end Erdos149

end
