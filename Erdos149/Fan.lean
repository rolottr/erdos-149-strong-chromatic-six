module

public import Erdos149.Square

/-!
# Fan (Erdős Problem #149)

`Fan`, `outside`, `remote`, `wings`, `limit`, `residual`, `fresh`, and the fan bound
`fan_bound` on the remote conflicts of a wing.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

structure Fan (C : G.ConnectedComponent) (d : ℕ) (T : Finset V) : Prop where
  hd : G.maxDegree ≤ d
  lo : 6 ≤ d
  reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d
  ct : ∀ a ∈ T, G.connectedComponentMk a = C
  sz : T.card = 3
  clique : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b

def outside (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (a : V) :=
  G.neighborFinset a \ T

noncomputable def remote (C : G.ConnectedComponent) (T : Finset V) :=
  (localEdges C).filter fun e => ∀ a ∈ T, a ∉ e

def wings (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  T.biUnion fun a => (outside G T a).image (fun x => s(a,x))

lemma wing_mem {e : Sym2 V} :
    e ∈ wings G T ↔ ∃ a ∈ T, ∃ x ∈ outside G T a, s(a,x) = e := by
  simp [wings]

lemma outer {u : V} (hx : x ∈ outside G T u) : G.Adj u x ∧ x ∉ T :=
  ⟨(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩

lemma rem_sub : remote C T ⊆ G.edgeFinset := fun _ h => (local_mem.mp (mem_filter.mp h).1).1

lemma away (ha : a ∈ T) : ∀ e ∈ remote C T, a ∉ e := fun _ h => (mem_filter.mp h).2 a ha

lemma outside_size (H : Fan C d T) (ha : a ∈ T) : (outside G T a).card = d-2 := by
  have eq : G.neighborFinset a ∩ T = T.erase a := by
    ext x
    simp only [mem_inter,mem_neighborFinset,mem_erase]
    exact ⟨fun h => ⟨h.1.ne.symm,h.2⟩,fun h => ⟨H.clique _ ha _ h.2 h.1.symm,h.2⟩⟩
  rw [outside,card_sdiff,inter_comm,eq,card_erase_of_mem ha,H.sz,card_neighborFinset_eq_degree,H.reg _ (H.ct _ ha)]

lemma wings_size (H : Fan C d T) : (wings G T).card ≤ 3*(d-2) := by
  rw [← H.sz]
  exact card_biUnion_le_card_mul _ _ _ (fun i hi => card_image_le.trans (outside_size H hi).le)

def limit (d : ℕ) := (d-3)*(d-1) + (d-1)*d

noncomputable def residual (C : G.ConnectedComponent) (T : Finset V) (a x : V) :=
  remote C T \ ((outside G T a).erase x).biUnion (star (remote C T))

noncomputable def fresh (C : G.ConnectedComponent) (T : Finset V) (a x : V) (d : ℕ) :=
  (branch G a x).filter fun y => (star (residual C T a x) y).card = d

theorem fan_bound (H : Fan C d T) (ha : a ∈ T) (hx : x ∈ outside G T a) :
    let b := (blocked G (remote C T) s(a,x)).card
    b ≤ limit d ∧
    (limit d ≤ b+1 → d-2 ≤ (fresh C T a x d).card ∧
      ∀ y ∈ branch G a x, y ∉ T ∧ y ∉ outside G T a) := by
  let E := remote C T
  let A := (outside G T a).erase x
  let U := A.biUnion (star E)
  let B := branch G a x
  let F := residual C T a x
  have ax := (outer hx).1
  have asz : A.card = d-3 := by
    unfold A; rw [card_erase_of_mem hx,outside_size H ha]; omega
  have bsz : B.card = d-1 := branch_size ax
    (H.reg _ ((ConnectedComponent.sound ax.symm.reachable).trans (H.ct _ ha)))
  have ub : U.card ≤ (d-3)*(d-1) := by
    rw [← asz]
    apply card_biUnion_le_card_mul
    intro z hz
    exact star_miss H.hd rem_sub (outer (mem_erase.mp hz).2).1.symm
      (fun h => away ha _ h (by simp))
  have cov : blocked G E s(a,x) ⊆ U ∪ B.biUnion (star F) := by
    intro e he
    obtain ⟨z,hz,ez⟩ := mem_biUnion.mp (cover (show E ⊆ G.edgeFinset from rem_sub) a x he)
    obtain ⟨ee,ze⟩ := mem_filter.mp ez
    by_cases eu : e ∈ U
    · exact mem_union_left _ eu
    rcases mem_union.mp hz with za|zb
    · have zt : z ∉ T := fun h => away h _ ee ze
      exact (eu (mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨(mem_erase.mp za).1,
        mem_sdiff.mpr ⟨(mem_erase.mp za).2,zt⟩⟩,ez⟩)).elim
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,zb,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ee,eu⟩,ze⟩⟩)
  have fsub : F ⊆ G.edgeFinset := sdiff_subset.trans rem_sub
  have cap (y) : (star F y).card ≤ d := (card_le_card (star_sub fsub y)).trans (by
    rw [card_incidenceFinset_eq_degree]; exact (G.degree_le_maxDegree y).trans H.hd)
  have total := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ub
    (show (B.biUnion (star F)).card ≤ ∑ y ∈ B, (star F y).card from card_biUnion_le)))
  have point (y) (_ : y ∈ B) :
      (star F y).card + 1 ≤ d + (if (star F y).card = d then 1 else 0) := by
    have := cap y
    split <;> omega
  have t := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,bsz] at t
  have le : (fresh C T a x d).card ≤ d-1 := (card_le_card (filter_subset _ B)).trans bsz.le
  change (∑ y ∈ B, (star F y).card) + (d-1) ≤ (d-1)*d + (fresh C T a x d).card at t
  dsimp only [limit]
  change (blocked G E s(a,x)).card ≤ _ ∧ (_ ≤ (blocked G E s(a,x)).card + 1 → _)
  constructor
  · omega
  intro tight
  refine ⟨by omega,?_⟩
  intro y hy
  have nz : (star F y).Nonempty := by
    by_contra empty
    have zero := not_nonempty_iff_eq_empty.mp empty
    have sm : (B.biUnion (star F)).card ≤ (d-1-1)*d := by
      have inc : B.biUnion (star F) ⊆ (B.erase y).biUnion (star F) := by
        intro e he
        obtain ⟨u,hu,eu⟩ := mem_biUnion.mp he
        by_cases uy : u = y
        · rw [uy,zero] at eu; contradiction
        exact mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨uy,hu⟩,eu⟩
      have h := (card_le_card inc).trans (stars_bound fsub H.hd _)
      rwa [card_erase_of_mem hy,bsz] at h
    have h := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ub sm))
    have := H.lo
    rw [show (d-1-1)*d = (d-1)*d - d by rw [Nat.sub_mul,one_mul]] at h
    have pos : d ≤ (d-1)*d := Nat.le_mul_of_pos_left d (by omega)
    omega
  obtain ⟨e,he⟩ := nz
  obtain ⟨ef,ye⟩ := mem_filter.mp he
  obtain ⟨ee,eu⟩ := mem_sdiff.mp ef
  exact ⟨fun h => away h e ee ye,fun h => eu (mem_biUnion.mpr
    ⟨y,mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_erase.mp hy).2).ne.symm,h⟩,
      mem_filter.mpr ⟨ee,ye⟩⟩)⟩
end Erdos149

end
