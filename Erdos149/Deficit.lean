module

public import Erdos149.Components

/-!
# Deficit (Erdős Problem #149)

Branches `branch`, shared neighbours `shared`, and the root deficit bound `root_deficit`.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {v w : V} {E : Finset (Sym2 V)}

def branch (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) := (G.neighborFinset w).erase v
def shared (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :=
  (branch G v w).filter fun x => ∃ u ∈ branch G w v, G.Adj x u

lemma star_sub (sub : E ⊆ G.edgeFinset) (x : V) : star E x ⊆ G.incidenceFinset x := by
  rw [incidenceFinset_eq_filter]
  exact filter_subset_filter _ sub

lemma branch_size (vw : G.Adj v w) (dw : G.degree w = d) : (branch G v w).card = d-1 := by
  unfold branch
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr vw.symm),card_neighborFinset_eq_degree,dw]

lemma star_miss (hd : G.maxDegree ≤ d) (sub : E ⊆ G.edgeFinset) {x u : V}
    (xu : G.Adj x u) (out : s(x,u) ∉ E) : (star E x).card ≤ d-1 := by
  have small : star E x ⊂ G.incidenceFinset x := by
    refine ⟨star_sub sub x,fun h => out (mem_filter.mp (h (show s(x,u) ∈ G.incidenceFinset x from ?_))).1⟩
    rw [incidenceFinset_eq_filter]
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr xu,by simp⟩
  have b := card_lt_card small
  rw [card_incidenceFinset_eq_degree] at b
  have := (G.degree_le_maxDegree x).trans hd
  omega

theorem root_deficit (hd : G.maxDegree ≤ d) (sub : E ⊆ G.edgeFinset)
    (miss : ∀ e ∈ E, v ∉ e) (vw : G.Adj v w) (dv : G.degree v = d) (dw : G.degree w = d) :
    (blocked G E s(v,w)).card + (shared G v w).card ≤ (d-1)*(d-1) + (d-1)*d := by
  let A := branch G w v
  let B := branch G v w
  let U := A.biUnion (star E)
  let F := E \ U
  have asz : A.card = d-1 := branch_size vw.symm dv
  have bsz : B.card = d-1 := branch_size vw dw
  have usz : U.card ≤ (d-1)*(d-1) := by
    conv => rhs; lhs; rw [← asz]
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro x hx
    have vx := (G.mem_neighborFinset _ _).mp (mem_erase.mp hx).2
    exact star_miss hd sub vx.symm (fun h => miss _ h (by simp))
  have cover' : blocked G E s(v,w) ⊆ U ∪ B.biUnion (star F) := by
    intro e he
    obtain ⟨x,hx,ex⟩ := mem_biUnion.mp (cover sub v w he)
    by_cases eu : e ∈ U
    · exact mem_union_left _ eu
    rcases mem_union.mp hx with xa|xb
    · exact (eu (mem_biUnion.mpr ⟨x,xa,ex⟩)).elim
    obtain ⟨ee,xe⟩ := mem_filter.mp ex
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,xb,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ee,eu⟩,xe⟩⟩)
  have fsub : F ⊆ G.edgeFinset := (sdiff_subset).trans sub
  have localBound : ∀ x ∈ B, (star F x).card + (if x ∈ shared G v w then 1 else 0) ≤ d := by
    intro x hx
    split
    · rename_i h
      obtain ⟨u,ua,xu⟩ := (mem_filter.mp h).2
      have out : s(x,u) ∉ F := by
        intro ef
        obtain ⟨ee,eu⟩ := mem_sdiff.mp ef
        exact eu (mem_biUnion.mpr ⟨u,ua,mem_filter.mpr ⟨ee,by simp⟩⟩)
      have := star_miss hd fsub xu out
      have := (G.degree_le_maxDegree v).trans hd
      have pos : 0 < G.degree v := card_pos.mpr ⟨w,(G.mem_neighborFinset v w).mpr vw⟩
      omega
    · rw [Nat.add_zero]
      exact (card_le_card (star_sub fsub x)).trans (by
        rw [card_incidenceFinset_eq_degree]
        exact (G.degree_le_maxDegree x).trans hd)
  have t := sum_le_sum localBound
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,bsz] at t
  have bb : B.filter (fun x => x ∈ shared G v w) = shared G v w :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [bb] at t
  have a := (card_le_card cover').trans ((card_union_le _ _).trans (Nat.add_le_add usz card_biUnion_le))
  omega
end Erdos149

end
