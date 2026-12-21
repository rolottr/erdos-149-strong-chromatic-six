module

public import Erdos149.Order

/-!
# Finish (Erdős Problem #149)

List-colouring completion `colour_last`, the colour-saving lemma `saved`, and `root_finish`,
which extends a colouring of the edges away from a root to all its spokes.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {E P R : Finset (Sym2 V)} {d k m : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem colour_last {c : Sym2 V → Fin k} (valid : Good G E c)
    (dis : Disjoint E R)
    (sizes : ∀ S ⊆ R, S.Nonempty →
      ∃ e ∈ S, ((blocked G E e).image c).card + S.card ≤ k) :
    ∃ b : Sym2 V → Fin k, Good G (E ∪ R) b ∧ ∀ e ∈ E, b e = c e := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with h|h
    · exact ⟨c,by simpa [h] using valid,fun _ _ => rfl⟩
    obtain ⟨e,he,bound⟩ := sizes R (Subset.refl _) h
    obtain ⟨b,hb,stay⟩ := ih _ (erase_ssubset he) (dis.mono_right (erase_subset _ _))
      (fun S ss => sizes S (ss.trans (erase_subset _ _)))
    have ne : e ∉ E ∪ R.erase e := by
      simp [disjoint_left.mp dis.symm he]
    have sub : (blocked G (E ∪ R.erase e) e).image b ⊆
        (blocked G E e).image c ∪ (R.erase e).image b := by
      intro i hi
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
      obtain ⟨hf,rest⟩ := mem_blocked.mp hf
      rcases mem_union.mp hf with fe|fr
      · exact mem_union_left _ (mem_image.mpr ⟨f,mem_blocked.mpr ⟨fe,rest⟩,(stay f fe).symm⟩)
      exact mem_union_right _ (mem_image_of_mem _ fr)
    have room := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le (s := R.erase e) (f := b)) _))
    rw [card_erase_of_mem he] at room
    have pos := card_pos.mpr h
    obtain ⟨a,ha,keep⟩ := extend hb e ne (by omega)
    have eq : insert e (E ∪ R.erase e) = E ∪ R := by
      rw [← union_insert,insert_erase he]
    rw [eq] at ha
    exact ⟨a,ha,fun f hf => (keep f (mem_union_left _ hf)).trans (stay f hf)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem saved (_h : P ⊆ E) (c : Sym2 V → Fin k) (e : Sym2 V)
    (allP : P ⊆ blocked G E e) :
    ((blocked G E e).image c).card + P.card ≤ (blocked G E e).card + (P.image c).card := by
  have sub : (blocked G E e).image c ⊆ ((blocked G E e) \ P).image c ∪ P.image c := by
    intro i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    by_cases fp : f ∈ P
    · exact mem_union_right _ (mem_image_of_mem _ fp)
    exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hf,fp⟩))
  have b := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := blocked G E e \ P) (f := c)) _))
  rw [card_sdiff_of_subset allP] at b
  have := card_le_card allP
  omega

theorem root_finish (hd : G.maxDegree ≤ d) (lo : 2 ≤ d) (room : (2*d-3)*d + m < k)
    (sub : E ⊆ G.edgeFinset) (dis : Disjoint E R)
    (roots : ∀ T, RegularSet G d T → ∃ x ∈ T, ∀ e ∈ E, x ∈ e → e ∈ P)
    (pre : P ⊆ E) (matchP : ∀ x, (star P x).card ≤ m)
    {c : Sym2 V → Fin k} (valid : Good G P c)
    (see : ∀ e ∈ R, P ⊆ blocked G E e)
    (budget : ∀ S ⊆ R, S.Nonempty → ∃ e ∈ S,
      (blocked G E e).card + (P.image c).card + S.card ≤ k + P.card) :
    ∃ b : Sym2 V → Fin k, Good G (E ∪ R) b := by
  obtain ⟨a,ha,stay⟩ := order_extend hd lo room sub roots pre matchP valid
  have eq : P.image a = P.image c := image_congr stay
  suffices sizes : ∀ S ⊆ R, S.Nonempty →
      ∃ e ∈ S, ((blocked G E e).image a).card + S.card ≤ k by
    obtain ⟨b,hb,_⟩ := colour_last ha dis sizes
    exact ⟨b,hb⟩
  intro S ss ne
  obtain ⟨e,he,h⟩ := budget S ss ne
  have t := saved pre a e (see e (ss he))
  rw [eq] at t
  exact ⟨e,he,by omega⟩
end Erdos149

end
