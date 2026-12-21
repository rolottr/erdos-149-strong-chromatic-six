module

public import Erdos149.Greedy
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stars (Erdős Problem #149)

Conflict centres of an edge (`centers`), the stars of a vertex in an edge set (`star`), the
cover of the conflict set (`cover`) and its size bounds (`size_centers`, `stars_bound`,
`conflict_bound`, `missing_star`).
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset (Sym2 V)} {x y u : V} {d : ℕ}

def centers (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  (G.neighborFinset x).erase y ∪ (G.neighborFinset y).erase x

def star (S : Finset (Sym2 V)) (v : V) := S.filter fun e => v ∈ e

lemma cover (sub : S ⊆ G.edgeFinset) (x y : V) :
    blocked G S s(x,y) ⊆ (centers G x y).biUnion (star S) := by
  intro f hf
  obtain ⟨fs,ne,bad⟩ := mem_blocked.mp hf
  by_contra out
  have avoid (a : V) (ha : a ∈ f) : a ∉ centers G x y :=
    fun ac => out (mem_biUnion.mpr ⟨a,ac,mem_filter.mpr ⟨fs,ha⟩⟩)
  have dis (a : V) (ha : a ∈ f) : a ≠ x ∧ a ≠ y := by
    obtain ⟨b,hb⟩ := Sym2.mem_iff_exists.mp ha
    have ab : G.Adj a b := by rw [hb] at fs; exact mem_edgeFinset.mp (sub fs)
    apply And.intro
    · rintro rfl
      exact avoid b (by rw [hb]; simp) (mem_union_left _ (mem_erase.mpr
        ⟨fun h => ne (by rw [hb,h]),(G.mem_neighborFinset _ _).mpr ab⟩))
    · rintro rfl
      exact avoid b (by rw [hb]; simp) (mem_union_right _ (mem_erase.mpr
        ⟨fun h => ne (by rw [hb,h]; exact Sym2.eq_swap),(G.mem_neighborFinset _ _).mpr ab⟩))
  apply bad
  intro v hv a ha
  obtain ⟨ax,ay⟩ := dis a ha
  rcases Sym2.mem_iff.mp hv with rfl|rfl
  · exact ⟨ax.symm,fun h => avoid a ha
      (mem_union_left _ (mem_erase.mpr ⟨ay,(G.mem_neighborFinset _ _).mpr h⟩))⟩
  · exact ⟨ay.symm,fun h => avoid a ha
      (mem_union_right _ (mem_erase.mpr ⟨ax,(G.mem_neighborFinset _ _).mpr h⟩))⟩

lemma size_centers (xy : G.Adj x y) :
    (centers G x y).card ≤ (G.degree x - 1) + (G.degree y - 1) := by
  unfold centers
  refine (card_union_le _ _).trans ?_
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr xy),
    card_erase_of_mem ((G.mem_neighborFinset _ _).mpr xy.symm)]
  exact le_rfl

lemma stars_bound (sub : S ⊆ G.edgeFinset) (hd : G.maxDegree ≤ d) (D : Finset V) :
    (D.biUnion (star S)).card ≤ D.card * d := by
  apply card_biUnion_le_card_mul
  intro v _
  have sub' : star S v ⊆ G.incidenceFinset v := by
    rw [incidenceFinset_eq_filter]
    exact filter_subset_filter _ sub
  exact (card_le_card sub').trans (by rw [card_incidenceFinset_eq_degree]
                                      exact (G.degree_le_maxDegree v).trans hd)

lemma conflict_bound (sub : S ⊆ G.edgeFinset) (hd : G.maxDegree ≤ d) (xy : G.Adj x y) :
    (blocked G S s(x,y)).card ≤ ((G.degree x - 1) + (G.degree y - 1)) * d :=
  (card_le_card (cover sub x y)).trans ((stars_bound sub hd _).trans
    (Nat.mul_le_mul_right d (size_centers xy)))

lemma missing_star (sub : S ⊆ G.edgeFinset) (hd : G.maxDegree ≤ d)
    (hu : u ∈ centers G x y) :
    (blocked G S s(x,y)).card ≤ ((centers G x y).card - 1) * d + (star S u).card := by
  have h := cover sub x y
  let D := centers G x y
  have h' : D.biUnion (star S) ⊆ (D.erase u).biUnion (star S) ∪ star S u := by
    intro e he
    obtain ⟨v,hv,ev⟩ := mem_biUnion.mp he
    by_cases vu : v = u
    · exact mem_union_right _ (vu ▸ ev)
    exact mem_union_left _ (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨vu,hv⟩,ev⟩)
  have b := stars_bound sub hd (D.erase u)
  rw [card_erase_of_mem (show u ∈ D from hu)] at b
  exact (card_le_card (h.trans h')).trans ((card_union_le _ _).trans (Nat.add_le_add_right b _))
end Erdos149

end
