module

public import Erdos149.Transversal

/-!
# Paint (Erdős Problem #149)

`NoTri`, `NoSquare`, and `paint`: turning a private, non-adjacent selection of branch
vertices into a precoloured strongly independent matching of edges.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {v : V} {J : Finset V} {f : V → V}

def NoTri (C : G.ConnectedComponent) : Prop :=
  ∀ a, G.connectedComponentMk a = C → ∀ x y, G.Adj a x → G.Adj a y → ¬ G.Adj x y

def NoSquare (C : G.ConnectedComponent) : Prop :=
  ∀ a, G.connectedComponentMk a = C → ∀ b, a ≠ b → ∀ x y, G.Adj a x → G.Adj b x →
    G.Adj a y → G.Adj b y → x = y

lemma paint_core (indep : ∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj i j)
    (sub : J ⊆ G.neighborFinset v) (pick : ∀ i ∈ J, f i ∈ branch G v i)
    (priv : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ G.Adj (f i) j)
    (g : V → Fin k) (proper : ∀ i ∈ J, ∀ j ∈ J, g i = g j → ¬ G.Adj (f i) (f j)) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (P = J.image (fun i => s(i,f i))) ∧ (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧ P.card = J.card ∧ (P.image c).card ≤ (J.image g).card := by
  let e := fun i => s(i,f i)
  let P := J.image e
  have adj (i) (hi : i ∈ J) := (G.mem_neighborFinset _ _).mp (sub hi)
  have link (i) (hi : i ∈ J) : G.Adj i (f i) :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp (pick i hi)).2
  have apart (i) (hi : i ∈ J) (j) (hj : j ∈ J) (ne : i ≠ j) (x) (hx : x ∈ e i)
      (y) (hy : y ∈ e j) : x ≠ y := by
    have ij := indep i hi j hj
    rcases Sym2.mem_iff.mp hx with rfl|rfl <;> rcases Sym2.mem_iff.mp hy with rfl|rfl
    · exact ne
    · intro h; exact ij (h.symm ▸ (link _ hj).symm)
    · intro h; exact ij (h ▸ link _ hi)
    · intro h; exact priv _ hi _ hj ne (h.symm ▸ (link _ hj).symm)
  have inj : Set.InjOn e J := by
    intro i hi j hj eq
    by_contra ne
    exact apart i hi j hj ne i (by simp [e]) i (by rw [← eq]; simp [e]) rfl
  have get : ∀ p : Sym2 V, ∃ a : Fin k, ∀ i ∈ J, e i = p → a = g i := by
    intro p
    by_cases h : p ∈ P
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact ⟨g j,fun i hi eq => congrArg g (inj hj hi eq.symm)⟩
    exact ⟨g v,fun i hi eq => (h (mem_image.mpr ⟨i,hi,eq⟩)).elim⟩
  choose c hc using get
  have ce (i) (hi : i ∈ J) := hc _ i hi rfl
  refine ⟨P,c,rfl,?_,?_,?_,card_image_of_injOn inj,card_le_card ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨_,_,adj i hi,pick i hi,rfl⟩
  · intro x
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,xp⟩ := mem_filter.mp hp
    obtain ⟨hq,xq⟩ := mem_filter.mp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    by_cases ne : i = j
    · rw [ne]
    exact (apart i hi j hj ne x xp x xq rfl).elim
  · intro p hp q hq pq eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have ne : i ≠ j := fun h => pq (congrArg e h)
    rw [ce i hi,ce j hj] at eq
    intro x hx y hy
    refine ⟨apart i hi j hj ne x hx y hy,?_⟩
    rcases Sym2.mem_iff.mp hx with rfl|rfl <;> rcases Sym2.mem_iff.mp hy with rfl|rfl
    · exact indep _ hi _ hj
    · exact fun h => priv _ hj _ hi ne.symm h.symm
    · exact priv _ hi _ hj ne
    · exact proper _ hi _ hj eq
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨i,hi,(ce i hi).symm⟩
lemma paint (tri : NoTri C) (cv : G.connectedComponentMk v = C)
    (sub : J ⊆ G.neighborFinset v) (pick : ∀ i ∈ J, f i ∈ branch G v i)
    (priv : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ G.Adj (f i) j)
    (g : V → Fin k) (proper : ∀ i ∈ J, ∀ j ∈ J, g i = g j → ¬ G.Adj (f i) (f j)) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧ P.card = J.card ∧ (P.image c).card ≤ (J.image g).card :=
  by
  obtain ⟨P,c,_,h⟩ := paint_core (fun i hi j hj => tri v cv i j ((G.mem_neighborFinset _ _).mp (sub hi))
    ((G.mem_neighborFinset _ _).mp (sub hj))) sub pick priv g proper
  exact ⟨P,c,h⟩
end Erdos149

end
