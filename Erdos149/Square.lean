module

public import Erdos149.Groups

/-!
# Square (Erdős Problem #149)

`square_demand`, `square_paint`, and `six_no_triangle_thm`, `six_triangle_free_thm`, the
public theorems `Erdos149.six_no_triangle` and `Erdos149.six_triangle_free` of
`Solution.lean`: triangle-free `6`-regular components are 56-edge-colourable.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k r : ℕ} {v : V}

theorem square_demand (sq : ¬ NoSquare C) (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d) :
    ∃ v, G.connectedComponentMk v = C ∧ ∃ r : ℕ,
      (∀ J ⊆ G.neighborFinset v, J.Nonempty →
        ∃ w ∈ J, J.card ≤ r + (shared G v w).card) ∧
      (r ≤ 1 ∨ (2 ≤ r ∧ r < d ∧ ∃ J ⊆ G.neighborFinset v,
        J.Nonempty ∧ ∀ w ∈ J, r + (shared G v w).card ≤ J.card)) := by
  unfold NoSquare at sq
  push Not at sq
  obtain ⟨v,cv,b,ne,x,y,vx,bx,vy,by',xy⟩ := sq
  obtain ⟨r,h,hr⟩ := demand (I := G.neighborFinset v) (fun w => (shared G v w).card)
  refine ⟨v,cv,r,h,?_⟩
  rcases hr with a|⟨a,J,ss,nj,top⟩
  · exact Or.inl a
  refine Or.inr ⟨a,?_,J,ss,nj,top⟩
  have n : (G.neighborFinset v).card = d := reg v cv
  by_contra fail
  obtain ⟨w,hw⟩ := nj
  have := top w hw
  have eq := eq_of_subset_of_card_le ss (by omega)
  have p := top x (by rw [eq]; exact (G.mem_neighborFinset _ _).mpr vx)
  have bs : b ∈ shared G v x := mem_filter.mpr
    ⟨mem_erase.mpr ⟨ne.symm,(G.mem_neighborFinset _ _).mpr bx.symm⟩,
      y,mem_erase.mpr ⟨xy.symm,(G.mem_neighborFinset _ _).mpr vy⟩,by'⟩
  have := card_pos.mpr (show (shared G v x).Nonempty from ⟨_,bs⟩)
  rw [eq] at p
  omega

theorem square_paint (hd : G.maxDegree ≤ d) (tri : NoTri C) (cv : G.connectedComponentMk v = C)
    (lo : 2 ≤ r) (hk : 2 ≤ k) (arith : r+1 ≤ 4 ∨ (r+1)*(d-1) < (r-1)*10)
    {I : Finset V} {W : V → Finset V} (sub : I ⊆ G.neighborFinset v)
    (num : I.card = r+1) (sz : ∀ i ∈ I, r-1 ≤ (W i).card)
    (ins : ∀ i ∈ I, W i ⊆ branch G v i)
    (priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ¬ G.Adj x j) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧ r + (P.image c).card ≤ 1 + P.card := by
  have vi (i) (hi : i ∈ I) := (G.mem_neighborFinset _ _).mp (sub hi)
  obtain ⟨f,ok,mass'⟩ := few_edges hd sub sz (by omega) ins priv
    (fun i hi j hj => tri v cv i j (vi i hi) (vi j hj))
  have pick (i) (hi : i ∈ I) := ins i hi (ok i hi)
  have tiny : I.card ≤ 4 ∨ mass G I f < 10 := by
    rcases arith with a|a
    · exact Or.inl (by omega)
    right
    rw [num] at mass'
    exact Nat.lt_of_mul_lt_mul_left (mass'.trans_lt a)
  obtain ⟨b,hb⟩ := two (G := G) (f := f) (I := I) (by
    intro i hi j _ l _
    have fi := (G.mem_neighborFinset _ _).mp (mem_erase.mp (pick i hi)).2
    exact tri _ ((ConnectedComponent.sound fi.symm.reachable).trans
      ((ConnectedComponent.sound (vi i hi).symm.reachable).trans cv)) _ _) tiny
  let a : Fin k := ⟨0,by omega⟩
  let z : Fin k := ⟨1,by omega⟩
  let g := fun i => if b i then a else z
  have proper (i) (hi : i ∈ I) (j) (hj : j ∈ I) (eq : g i = g j) : ¬ G.Adj (f i) (f j) := by
    apply hb i hi j hj
    have e := congrArg Fin.val eq
    cases bi : b i <;> cases bj : b j <;> simp [g,bi,bj,a,z] at e ⊢
  obtain ⟨P,c,near,ma,valid,pn,pc⟩ := paint tri cv sub pick
    (fun i hi j hj ne => priv i hi j hj ne _ (ok i hi)) g proper
  have inc : I.image g ⊆ {a,z} := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    unfold g
    split <;> simp
  have := pc.trans ((card_le_card inc).trans card_le_two)
  exact ⟨P,c,near,ma,valid,by omega⟩

theorem six_no_triangle_thm (hd : G.maxDegree ≤ 6)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = 6)
    (tri : NoTri C) : ∃ c : Sym2 V → Fin 56, Good G (localEdges C) c := by
  by_cases sq : NoSquare C
  · exact girth_component_thm hd (by decide) (by decide) (by decide) reg tri sq
  obtain ⟨v,cv,r,need,hr⟩ := square_demand sq reg
  rcases hr with low|⟨lo,lt,J,ss,nj,deficit⟩
  · refine regular_root (P := ∅) (c := fun _ => (0 : Fin 56)) hd (by decide) (by decide)
      (by decide) reg cv (by simp) (by simp [star]) (by simp [Good]) ?_
    intro I sub ne
    obtain ⟨w,hw,h⟩ := need I sub ne
    exact ⟨w,hw,by simp; omega⟩
  obtain ⟨I,W,sub,num,sz,ins,priv⟩ := groups reg cv ss nj deficit lo lt
  obtain ⟨P,c,near,ma,valid,save⟩ := square_paint (k := 56) hd tri cv lo (by decide)
    (by omega) sub num sz ins priv
  refine regular_root hd (by decide) (by decide) (by decide) reg cv near ma valid ?_
  intro S s h
  obtain ⟨w,hw,hw'⟩ := need S s h
  exact ⟨w,hw,by omega⟩

theorem six_triangle_free_thm (hd : G.maxDegree ≤ 6) (h : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 56 :=
  regular_reduction_thm hd (by decide) (by decide) fun C reg => six_no_triangle_thm hd reg (h C)
end Erdos149

end
