module

public import Erdos149.Pinned

/-!
# Greedy (Erdős Problem #149)

Partial valid colourings (`Good`), conflict sets (`blocked`), greedy extension and peeling
(`extend`, `peel`), and the passage from a peelable edge set to `G.strongChromaticIndex`
(`to_index`, `degree_six_of_thin`).
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {s : Finset (Sym2 V)} {k : ℕ}

def Good (G : SimpleGraph V) (s : Finset (Sym2 V)) (c : Sym2 V → Fin k) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → c e = c f → G.StronglyIndependent e f

noncomputable def blocked (G : SimpleGraph V) (s : Finset (Sym2 V)) (e : Sym2 V) :=
  s.filter fun f => f ≠ e ∧ ¬ G.StronglyIndependent e f

lemma mem_blocked {e f : Sym2 V} : f ∈ blocked G s e ↔ f ∈ s ∧ f ≠ e ∧ ¬ G.StronglyIndependent e f := mem_filter

variable [DecidableEq V]
lemma extend {c : Sym2 V → Fin k} (hc : Good G s c) (e : Sym2 V) (he : e ∉ s)
    (room : ((blocked G s e).image c).card < k) :
    ∃ d : Sym2 V → Fin k, Good G (insert e s) d ∧ ∀ f ∈ s, d f = c f := by
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show ((blocked G s e).image c).card < (univ : Finset (Fin k)).card by simpa using room)
  let d := Function.update c e a
  have keep : ∀ f ∈ s, d f = c f := fun f hf =>
    Function.update_of_ne (show f ≠ e by rintro rfl; contradiction) _ _
  have ok (f) (hf : f ∈ s) (eq : d e = d f) : G.StronglyIndependent e f := by
    by_contra hn
    rw [keep f hf] at eq
    apply ha
    exact mem_image.mpr ⟨f,mem_blocked.mpr ⟨hf,by rintro rfl; contradiction,hn⟩,
      eq.symm.trans (Function.update_self _ _ _)⟩
  refine ⟨d,?_,keep⟩
  intro x hx y hy ne eq
  rcases mem_insert.mp hx with rfl | xs <;> rcases mem_insert.mp hy with rfl | ys
  · contradiction
  · exact ok y ys eq
  · intro u hu v hv
    have h := ok x xs eq.symm v hv u hu
    exact ⟨Ne.symm h.1,fun a => h.2 a.symm⟩
  · rw [keep x xs,keep y ys] at eq
    exact hc x xs y ys ne eq

theorem peel (G : SimpleGraph V) (E : Finset (Sym2 V))
    (thin : ∀ s ⊆ E, s.Nonempty → ∃ e ∈ s, (blocked G s e).card ≤ 55) :
    ∃ c : Sym2 V → Fin 56, Good G E c := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => 0,by simp [Good,h]⟩
    obtain ⟨e,he,hb⟩ := thin E (Subset.refl _) h
    obtain ⟨c,hc⟩ := ih (E.erase e) (erase_ssubset he)
      (fun s hs => thin s (hs.trans (erase_subset _ _)))
    have sub : blocked G (E.erase e) e ⊆ blocked G E e := by
      intro f hf
      obtain ⟨fe,rest⟩ := mem_blocked.mp hf
      exact mem_blocked.mpr ⟨mem_of_mem_erase fe,rest⟩
    obtain ⟨d,hd,_⟩ := extend hc e (notMem_erase _ _)
      (lt_of_le_of_lt (card_image_le.trans (card_le_card sub)) (by omega))
    exact ⟨d,by rwa [insert_erase he] at hd⟩

omit [DecidableEq V] in
theorem to_index [Fintype V] [DecidableRel G.Adj]
    (c : Sym2 V → Fin k) (hc : Good G G.edgeFinset c) :
    G.strongChromaticIndex ≤ k := by
  apply Nat.sInf_le
  refine ⟨fun e => c e.val,?_⟩
  intro e f ne eq
  exact hc _ (mem_edgeFinset.mpr e.property) _ (mem_edgeFinset.mpr f.property)
    (fun h => ne (Subtype.ext h)) eq
theorem degree_six_of_thin [Fintype V] [DecidableRel G.Adj]
    (thin : ∀ s ⊆ G.edgeFinset, s.Nonempty → ∃ e ∈ s, (blocked G s e).card ≤ 55) :
    G.strongChromaticIndex ≤ 56 := by
  obtain ⟨c,hc⟩ := peel G G.edgeFinset thin
  exact to_index c hc
end Erdos149

end
