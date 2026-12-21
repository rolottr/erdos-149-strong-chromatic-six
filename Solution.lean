module

public import Erdos149.Six

/-!
# Solution: Erdős Problem #149 — strong chromatic index at most 56 for maximum degree at most 6

Proves the ten theorems stated in `Challenge.lean`. Each proof is the corresponding theorem of
the project: `degree_six_thm` (`Erdos149/Six.lean`), `regular_reduction_thm`
(`Erdos149/Components.lean`), `six_irregular_thm` (`Erdos149/Order.lean`), `girth_component_thm`
and `six_girth_thm` (`Erdos149/Girth.lean`), `six_no_triangle_thm` and `six_triangle_free_thm`
(`Erdos149/Square.lean`), `spoke_complete_thm`, `triangle_component_thm` and `fan_exists_thm`
(`Erdos149/Triangle.lean`), the last of the twenty modules `Erdos149/Pinned.lean` to
`Erdos149/Six.lean`. The statements are the same as in `Challenge.lean`, in the same `variable`
contexts, and the definitions they mention (`SimpleGraph.StronglyIndependent`,
`SimpleGraph.IsStrongEdgeColoring`, `SimpleGraph.strongChromaticIndex`, `Good`, `localEdges`,
`RegularSet`, `NoTri`, `NoSquare`, `Fan`, `outside`, `remote`, `wings` and `PairDK`) are those of
the files whose text `Challenge.lean` copies. There is no `sorry`, `admit` or `native_decide` in
this file or in anything it imports, and the ten theorems depend only on `propext`,
`Classical.choice` and `Quot.sound` (`scripts/lean_gate.py` checks this out of band).
-/

@[expose] public section

namespace Erdos149

open Finset SimpleGraph

section Six

/-- **Strong chromatic index at most 56**: every finite simple graph of maximum degree at most
`6` has strong chromatic index at most `56`. -/
theorem degree_six (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 6) : G.strongChromaticIndex ≤ 56 :=
  degree_six_thm V G hd

end Six

section Components

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d k : ℕ}

/-- **Reduction to regular components**: if every `d`-regular connected component has a good
`k`-edge-colouring and `(2d - 3)d < k`, then `G.strongChromaticIndex ≤ k`. -/
theorem regular_reduction (hd : G.maxDegree ≤ d) (lo : 2 ≤ d) (room : (2*d-3)*d < k)
    (solve : ∀ C : G.ConnectedComponent, (∀ x, G.connectedComponentMk x = C → G.degree x = d) →
      ∃ c : Sym2 V → Fin k, Good G (localEdges C) c) : G.strongChromaticIndex ≤ k :=
  regular_reduction_thm hd lo room solve

end Components

section Order

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {E P : Finset (Sym2 V)} {d k m : ℕ}

/-- **No regular component**: a graph of maximum degree at most `6` with no `6`-regular vertex
set has strong chromatic index at most `56`. -/
theorem six_irregular (hd : G.maxDegree ≤ 6) (irr : ∀ T, ¬ RegularSet G 6 T) :
    G.strongChromaticIndex ≤ 56 :=
  six_irregular_thm hd irr

end Order

section Girth

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ}

/-- **Girth at least five**: a `d`-regular component (`d ≥ 3`) with no triangle and no `4`-cycle
is `k`-edge-colourable when `(d-1)(d-1) + (d-1)d + 1 ≤ k`. -/
theorem girth_component (hd : G.maxDegree ≤ d) (lo : 3 ≤ d) (room : (2*d-3)*d + 1 < k)
    (bound : (d-1)*(d-1) + (d-1)*d + 1 ≤ k)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d)
    (tri : NoTri C) (sq : NoSquare C) :
    ∃ b : Sym2 V → Fin k, Good G (localEdges C) b :=
  girth_component_thm hd lo room bound reg tri sq

/-- A graph of maximum degree at most `6` whose components have no triangle and no `4`-cycle
has strong chromatic index at most `56`. -/
theorem six_girth (hd : G.maxDegree ≤ 6)
    (h : ∀ C : G.ConnectedComponent, NoTri C ∧ NoSquare C) : G.strongChromaticIndex ≤ 56 :=
  six_girth_thm hd h

end Girth

section Square

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k r : ℕ} {v : V}

/-- **Triangle-free `6`-regular component**: it is `56`-edge-colourable. -/
theorem six_no_triangle (hd : G.maxDegree ≤ 6)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = 6)
    (tri : NoTri C) : ∃ c : Sym2 V → Fin 56, Good G (localEdges C) c :=
  six_no_triangle_thm hd reg tri

/-- A graph of maximum degree at most `6` whose components are triangle-free has strong
chromatic index at most `56`. -/
theorem six_triangle_free (hd : G.maxDegree ≤ 6) (h : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 56 :=
  six_triangle_free_thm hd h

end Square

section Triangle

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

/-- **Wings complete**: for a fan and `(d, k) ∈ {(6, 56), (7, 79)}`, the remote edges together
with the wings of `T` have a good `k`-edge-colouring. -/
theorem spoke_complete (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (remote C T ∪ wings G T) c :=
  spoke_complete_thm H dk

/-- **Triangle component**: a component of maximum degree at most `d ≥ 6` that contains a
triangle, with `(d, k) ∈ {(6, 56), (7, 79)}`, is `k`-edge-colourable. -/
theorem triangle_component (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (localEdges C) c :=
  triangle_component_thm H dk

/-- **Fan existence**: a `d`-regular component (`d ≥ 6`) that contains a triangle contains a
triangle `T` with `Fan C d T`. -/
theorem fan_exists (hd : G.maxDegree ≤ d) (lo : 6 ≤ d)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d) (tri : ¬ NoTri C) :
    ∃ T, Fan C d T :=
  fan_exists_thm hd lo reg tri

end Triangle

end Erdos149

end
