module

public import Erdos149.Reserve

/-!
# Selective (Erdős Problem #149)

`PairDK`, `tightAt`, `select_at`, and `triangle_lists`: the monochromatic pair at a
tight triangle vertex and the wing list sizes it yields.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

def PairDK (d k : ℕ) := (d = 6 ∧ k = 56) ∨ (d = 7 ∧ k = 79)
def tightAt (C : G.ConnectedComponent) (d : ℕ) (T : Finset V) (a : V) :=
  ∀ x ∈ outside G T a, limit d ≤ (blocked G (remote C T) s(a,x)).card + 1

theorem select_at (H : Fan C d T) (dk : PairDK d k) (ha : a ∈ T) (tight : tightAt C d T a) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      P ⊆ remote C T ∧ (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧
      P.card = d-4 ∧ (P.image c).card ≤ 1 ∧
      ∀ x ∈ outside G T a, P ⊆ blocked G (remote C T) s(a,x) := by
  let I := outside G T a
  let W := fun x => fresh C T a x d
  have info (i) (hi : i ∈ I) := (fan_bound H ha hi).2 (tight i hi)
  have link (i) (_ : i ∈ I) (y) (hy : y ∈ W i) : G.Adj i y :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_filter.mp hy).1).2
  have dis : (I : Set V).PairwiseDisjoint W := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun y yi yj => private_fresh H ha hi yi hj ne (link j hj y yj).symm
  have casesD : d = 6 ∨ d = 7 := dk.imp And.left And.left
  obtain ⟨J,sub,jc,f,ok⟩ := reserve H.hd casesD (outside_size H ha)
    (fun i hi => (info i hi).1) dis link
    (fun i hi y hy => ((info i hi).2 y (mem_filter.mp hy).1).2) (d-4) le_rfl
  have independent (i) (hi : i ∈ J) (j) (hj : j ∈ J) : ¬ G.Adj i j := by
    intro ij
    have ja : j ≠ a := fun e => (outer (sub hj)).2 (e.symm ▸ ha)
    exact ((info i (sub hi)).2 j (mem_erase.mpr ⟨ja,(G.mem_neighborFinset _ _).mpr ij⟩)).2 (sub hj)
  let z : Fin k := ⟨0,by unfold PairDK at dk; omega⟩
  obtain ⟨P,c,eq,_,ma,valid,pn,pc⟩ := paint_core (f := f) (v := a) independent
    (fun _ hi => (mem_sdiff.mp (sub hi)).1)
    (fun i hi => (mem_filter.mp (ok.1 i hi)).1)
    (fun i hi j hj ne => private_fresh H ha (sub hi) (ok.1 i hi) (sub hj) ne)
    (fun _ => z) (fun i hi j hj _ => ok.2 i hi j hj)
  have inc : P ⊆ remote C T := by
    rw [eq]
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have ai := (outer (sub hi)).1
    refine mem_filter.mpr ⟨local_adj ((ConnectedComponent.sound ai.symm.reachable).trans (H.ct a ha))
      (link i (sub hi) _ (ok.1 i hi)),?_⟩
    intro b hb h
    rcases Sym2.mem_iff.mp h with rfl|rfl
    · exact (outer (sub hi)).2 hb
    exact ((info i (sub hi)).2 _ (mem_filter.mp (ok.1 i hi)).1).1 hb
  have one : (J.image (fun _ => z)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hy
    rfl
  refine ⟨P,c,inc,ma,valid,pn.trans jc,pc.trans one,?_⟩
  intro x hx e he
  refine mem_blocked.mpr ⟨inc he,fun h => away ha _ (inc he) (by rw [h]; simp),?_⟩
  rw [eq] at he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact fun h => (h a (by simp) i (by simp)).2 (outer (sub hi)).1

lemma wing_dis : Disjoint (remote C T) (wings G T) := by
  apply Finset.disjoint_left.mpr
  intro e he hw
  obtain ⟨a,ha,x,_,rfl⟩ := wing_mem.mp hw
  exact away ha _ he (by simp)

theorem triangle_lists (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (remote C T) c ∧
      ∃ L ⊆ wings G T, 2 ≤ L.card ∧ ∀ e ∈ L,
        ((blocked G (remote C T) e).image c).card + 3*(d-2) ≤ k := by
  have room : (2*d-3)*d + 1 < k := by rcases dk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have lo : 2 ≤ d := le_trans (by decide : 2 ≤ 6) H.lo
  have sub : remote C T ⊆ localEdges C := filter_subset _ _
  by_cases ex : ∃ a ∈ T, tightAt C d T a
  · obtain ⟨a,ha,t⟩ := ex
    obtain ⟨P,c,inc,ma,valid,pn,pc,see⟩ := select_at H dk ha t
    obtain ⟨b,hb,stay⟩ := order_extend H.hd lo room rem_sub
      (rooted (H.ct a ha) sub (away ha)) inc ma valid
    refine ⟨b,hb,(outside G T a).image (fun x => s(a,x)),?_,?_,?_⟩
    · exact fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩
    · have inj : Set.InjOn (fun x => s(a,x)) (outside G T a) := by
        intro x hx y hy e
        change s(a,x) = s(a,y) at e
        have h : x ∈ s(a,y) := by rw [← e]; simp
        exact (Sym2.mem_iff.mp h).resolve_left (outer hx).1.ne.symm
      rw [card_image_of_injOn inj,outside_size H ha]; have := H.lo; omega
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have h := saved inc b _ (see x hx)
    rw [show P.image b = P.image c from image_congr stay] at h
    have cap := (fan_bound H ha hx).1
    unfold limit at cap
    rcases dk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  unfold tightAt at ex
  push Not at ex
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < T.card by rw [H.sz]; decide)
  obtain ⟨c,hc,_⟩ := order_extend (P := ∅) (c := fun _ => (⟨0,by omega⟩ : Fin k))
    H.hd lo room rem_sub (rooted (H.ct a ha) sub (away ha)) (empty_subset _)
    (by simp [star]) (by simp [Good])
  obtain ⟨x,hx,sx⟩ := ex a ha
  obtain ⟨y,hy,sy⟩ := ex b hb
  have ne : s(a,x) ≠ s(b,y) := by
    intro h
    have e : a ∈ s(b,y) := h ▸ (show a ∈ s(a,x) by simp)
    exact (outer hy).2 ((Sym2.mem_iff.mp e).resolve_left ab ▸ ha)
  have enough (e : Sym2 V) (he : (blocked G (remote C T) e).card + 1 < limit d) :
      ((blocked G (remote C T) e).image c).card + 3*(d-2) ≤ k := by
    apply le_trans (Nat.add_le_add_right card_image_le _)
    unfold limit at he
    rcases dk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  refine ⟨c,hc,{s(a,x),s(b,y)},insert_subset (wing_mem.mpr ⟨a,ha,x,hx,rfl⟩)
    (singleton_subset_iff.mpr (wing_mem.mpr ⟨b,hb,y,hy,rfl⟩)),(card_pair_eq_two_iff.mpr ne).ge,?_⟩
  intro e he
  rcases mem_insert.mp he with rfl|h
  · exact enough _ sx
  rw [mem_singleton.mp h]
  exact enough _ sy
end Erdos149

end
