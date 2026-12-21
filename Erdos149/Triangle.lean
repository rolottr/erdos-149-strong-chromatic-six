module

public import Erdos149.Selective

/-!
# Triangle (Erdős Problem #149)

`spoke_complete_thm`, `triangle_component_thm` and `fan_exists_thm`, the public theorems
`Erdos149.spoke_complete`, `Erdos149.triangle_component` and `Erdos149.fan_exists` of
`Solution.lean`, with the completion lemma `add_light`.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

theorem spoke_complete_thm (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (remote C T ∪ wings G T) c := by
  obtain ⟨c,hc,L,lw,sz,large⟩ := triangle_lists H dk
  have cap := wings_size H
  suffices sizes : ∀ S ⊆ wings G T, S.Nonempty →
      ∃ e ∈ S, ((blocked G (remote C T) e).image c).card + S.card ≤ k by
    obtain ⟨b,hb,_⟩ := colour_last hc wing_dis sizes
    exact ⟨b,hb⟩
  intro S ss ne
  by_cases hit : ∃ e ∈ S, e ∈ L
  · obtain ⟨e,he,hl⟩ := hit
    exact ⟨e,he,(Nat.add_le_add_left ((card_le_card ss).trans cap) _).trans (large e hl)⟩
  have inc : L ⊆ wings G T \ S := fun e he =>
    mem_sdiff.mpr ⟨lw he,fun h => hit ⟨_,h,he⟩⟩
  have small := card_le_card inc
  rw [card_sdiff_of_subset ss] at small
  obtain ⟨e,he⟩ := ne
  refine ⟨e,he,?_⟩
  obtain ⟨a,ha,x,hx,rfl⟩ := wing_mem.mp (ss he)
  have b := (card_image_le (f := c)).trans (fan_bound H ha hx).1
  unfold limit at b
  rcases dk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma add_light {E F : Finset (Sym2 V)} (sub : E ⊆ F)
    (painted : ∃ c : Sym2 V → Fin k, Good G E c)
    (light : ∀ e ∈ F, e ∉ E → (blocked G F e).card < k) :
    ∃ c : Sym2 V → Fin k, Good G F c := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F ⊆ E
    · rwa [Subset.antisymm h sub]
    obtain ⟨e,he,miss⟩ := not_subset.mp h
    have le (f) : blocked G (F.erase e) f ⊆ blocked G F f := by
      intro p hp
      obtain ⟨hp,rest⟩ := mem_blocked.mp hp
      exact mem_blocked.mpr ⟨mem_of_mem_erase hp,rest⟩
    obtain ⟨b,hb⟩ := ih _ (erase_ssubset he) (fun f hf =>
      mem_erase.mpr ⟨by rintro rfl; contradiction, sub hf⟩)
      (fun f hf nf => (card_le_card (le f)).trans_lt (light f (mem_of_mem_erase hf) nf))
    obtain ⟨c,hc,_⟩ := extend hb e (notMem_erase _ _)
      ((card_image_le.trans (card_le_card (le e))).trans_lt (light e he miss))
    rw [insert_erase he] at hc
    exact ⟨c,hc⟩

theorem triangle_component_thm (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (localEdges C) c := by
  have sub : remote C T ∪ wings G T ⊆ localEdges C := by
    refine union_subset (filter_subset _ _) ?_
    intro e he
    obtain ⟨a,ha,x,hx,rfl⟩ := wing_mem.mp he
    exact local_adj (H.ct a ha) (outer hx).1
  apply add_light sub (spoke_complete_thm H dk)
  intro e he miss
  have touch : ∃ a ∈ T, a ∈ e := by
    by_contra fail
    exact miss (mem_union_left _ (mem_filter.mpr ⟨he,fun a ha h => fail ⟨a,ha,h⟩⟩))
  obtain ⟨a,ha,ae⟩ := touch
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ae
  have ab : G.Adj a b := mem_edgeFinset.mp (local_mem.mp he).1
  have hb : b ∈ T := by
    by_contra nb
    exact miss (mem_union_right _ (wing_mem.mpr ⟨a,ha,b,
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,nb⟩,rfl⟩))
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < T.card by rw [H.sz]; exact card_le_two.trans_lt (by decide))
  simp only [mem_insert,mem_singleton,not_or] at nz
  let A := branch G b a
  let B := branch G a b
  have ia : z ∈ A := mem_erase.mpr ⟨nz.2,(G.mem_neighborFinset _ _).mpr (H.clique _ ha _ hz (Ne.symm nz.1))⟩
  have ib : z ∈ B := mem_erase.mpr ⟨nz.1,(G.mem_neighborFinset _ _).mpr (H.clique _ hb _ hz (Ne.symm nz.2))⟩
  have pos := card_pos.mpr (show (A ∩ B).Nonempty from ⟨z,mem_inter.mpr ⟨ia,ib⟩⟩)
  have sz := card_union_add_card_inter A B
  have sa : A.card = d-1 := branch_size ab.symm (H.reg _ (H.ct _ ha))
  have sb : B.card = d-1 := branch_size ab (H.reg _ (H.ct _ hb))
  have small : (centers G a b).card ≤ 2*d-3 := by change (A ∪ B).card ≤ _; omega
  have inc : localEdges C ⊆ G.edgeFinset := fun _ h => (local_mem.mp h).1
  apply ((card_le_card (cover inc a b)).trans ((stars_bound inc H.hd _).trans
    (Nat.mul_le_mul_right d small))).trans_lt
  rcases dk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem fan_exists_thm (hd : G.maxDegree ≤ d) (lo : 6 ≤ d)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d) (tri : ¬ NoTri C) :
    ∃ T, Fan C d T := by
  unfold NoTri at tri
  push Not at tri
  obtain ⟨a,ca,x,y,ax,ay,xy⟩ := tri
  refine ⟨{a,x,y},hd,lo,reg,?_,?_,?_⟩
  · intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl
    · exact ca
    · exact (ConnectedComponent.sound ax.symm.reachable).trans ca
    · exact (ConnectedComponent.sound ay.symm.reachable).trans ca
  · rw [card_insert_of_notMem (by simp [ax.ne,ay.ne]),card_pair_eq_two_iff.mpr xy.ne]
  intro i hi j hj ne
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | contradiction | assumption | exact ax.symm | exact ay.symm | exact xy.symm
end Erdos149

end
