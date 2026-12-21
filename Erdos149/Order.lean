module

public import Erdos149.Stars

/-!
# Order (Erdős Problem #149)

`RegularSet` and the BFS peeling theorem `order_extend`: with `(2d - 3)d + m < k`, a partial
colouring of a matching `P` extends over every edge set whose regular vertex sets contain a root.
`irregular` (generic `d`, `k`) and `six_irregular_thm`, the public theorem
`Erdos149.six_irregular` of `Solution.lean`; `seven_irregular` is the same at `d = 7`.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {E P : Finset (Sym2 V)} {d k m : ℕ}

def RegularSet (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (T : Set V) : Prop :=
  T.Nonempty ∧ (∀ x ∈ T, G.degree x = d) ∧ ∀ x ∈ T, ∀ u, G.Adj x u → u ∈ T

theorem order_extend (hd : G.maxDegree ≤ d) (lo : 2 ≤ d)
    (room : (2*d-3)*d + m < k) (sub : E ⊆ G.edgeFinset)
    (roots : ∀ T, RegularSet G d T → ∃ x ∈ T, ∀ e ∈ E, x ∈ e → e ∈ P)
    (pre : P ⊆ E) (matchP : ∀ x, (star P x).card ≤ m)
    {c : Sym2 V → Fin k} (valid : Good G P c) :
    ∃ b : Sym2 V → Fin k, Good G E b ∧ ∀ e ∈ P, b e = c e := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases ep : E ⊆ P
    · exact ⟨c,by rwa [Subset.antisymm ep pre],fun _ _ => rfl⟩
    have step : ∃ e ∈ E, e ∉ P ∧ (blocked G E e).card < k := by
      by_contra fail
      let T : Set V := {x | ∃ e ∈ E, e ∉ P ∧ x ∈ e}
      have dense (x y : V) (he : s(x,y) ∈ E) (hp : s(x,y) ∉ P) :
          G.degree x = d ∧ ∀ u, G.Adj x u → u ∈ T := by
        have xy : G.Adj x y := mem_edgeFinset.mp (sub he)
        have lower : k ≤ (blocked G E s(x,y)).card :=
          le_of_not_gt fun h => fail ⟨_,he,hp,h⟩
        have dx := (G.degree_le_maxDegree x).trans hd
        have dy := (G.degree_le_maxDegree y).trans hd
        constructor
        · by_contra ne
          have h := (conflict_bound sub hd xy).trans
            (Nat.mul_le_mul_right d (show G.degree x - 1 + (G.degree y - 1) ≤ 2*d-3 by omega))
          omega
        intro u xu
        by_cases uy : u = y
        · exact ⟨_,he,hp,by rw [uy]; simp⟩
        by_contra miss
        have us : star E u ⊆ star P u := by
          intro f hf
          obtain ⟨fe,uf⟩ := mem_filter.mp hf
          exact mem_filter.mpr ⟨by by_contra fp; exact miss ⟨_,fe,fp,uf⟩,uf⟩
        have small := (card_le_card us).trans (matchP u)
        have hu : u ∈ centers G x y :=
          mem_union_left _ (mem_erase.mpr ⟨uy,(G.mem_neighborFinset _ _).mpr xu⟩)
        have sz := size_centers xy
        have h := (missing_star sub hd hu).trans (Nat.add_le_add
          (Nat.mul_le_mul_right d (show (centers G x y).card - 1 ≤ 2*d-3 by omega)) small)
        omega
      have allT (x) (hx : x ∈ T) : G.degree x = d ∧ ∀ u, G.Adj x u → u ∈ T := by
        obtain ⟨e,he,hp,hx⟩ := hx
        obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
        exact dense x y he hp
      obtain ⟨e,he,hp⟩ := not_subset.mp ep
      have ne : T.Nonempty := by
        induction e using Sym2.ind with
        | _ a b => exact ⟨a,_,he,hp,by simp⟩
      obtain ⟨x,hx,root⟩ := roots T ⟨ne,fun v hv => (allT v hv).1,fun v hv => (allT v hv).2⟩
      obtain ⟨f,hf,fp,xf⟩ := hx
      exact fp (root f hf xf)
    obtain ⟨e,he,hp,hb⟩ := step
    have inc : P ⊆ E.erase e := fun f hf =>
      mem_erase.mpr ⟨by rintro rfl; contradiction,pre hf⟩
    obtain ⟨b,hb',keep⟩ := ih _ (erase_ssubset he) ((erase_subset _ _).trans sub)
      (by
        intro T hT
        obtain ⟨x,hx,r⟩ := roots T hT
        exact ⟨x,hx,fun f hf => r f (mem_of_mem_erase hf)⟩) inc
    have bs : blocked G (E.erase e) e ⊆ blocked G E e := by
      intro f hf
      obtain ⟨fe,rest⟩ := mem_blocked.mp hf
      exact mem_blocked.mpr ⟨mem_of_mem_erase fe,rest⟩
    obtain ⟨a,ha,eq⟩ := extend hb' e (notMem_erase _ _)
      (lt_of_le_of_lt (card_image_le.trans (card_le_card bs)) hb)
    exact ⟨a,by rwa [insert_erase he] at ha,fun f hf => (eq f (inc hf)).trans (keep f hf)⟩

theorem irregular (hd : G.maxDegree ≤ d) (lo : 2 ≤ d) (room : (2*d-3)*d < k)
    (irr : ∀ T, ¬ RegularSet G d T) : G.strongChromaticIndex ≤ k := by
  obtain ⟨b,hb,_⟩ := order_extend (P := ∅) (m := 0) (c := fun _ => (⟨0,by omega⟩ : Fin k))
    hd lo room (Subset.refl G.edgeFinset) (fun T ht => (irr T ht).elim)
    (empty_subset _) (by simp [star]) (by simp [Good])
  exact to_index b hb

theorem six_irregular_thm (hd : G.maxDegree ≤ 6) (irr : ∀ T, ¬ RegularSet G 6 T) :
    G.strongChromaticIndex ≤ 56 := irregular hd (by decide) (by decide) irr

theorem seven_irregular (hd : G.maxDegree ≤ 7) (irr : ∀ T, ¬ RegularSet G 7 T) :
    G.strongChromaticIndex ≤ 79 := irregular hd (by decide) (by decide) irr
end Erdos149

end
