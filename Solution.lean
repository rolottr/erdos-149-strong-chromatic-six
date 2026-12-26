module

public import Erdos149.Six
public import Erdos149.Seven
public import Erdos149.Uniform
public import Erdos149.GirthFive
public import Erdos149.TriangleFreeLinear

/-!
# Solution: Erdős Problem #149 — strong chromatic index at most 56 (Δ ≤ 6), 79 (Δ ≤ 7), 2d² − 2d − 6 for every `d ≥ 8`, 2d² − 3d + 2 for girth at least 5 (`d ≥ 3`), and 2d² − 3d + 3 for every triangle-free graph with `d ≥ 5`

Proves the seventeen theorems stated in `Challenge.lean`. Each proof is the corresponding theorem of
the project: `degree_six_thm` (`Erdos149/Six.lean`), `degree_seven_thm`, `seven_no_triangle_thm`
and `seven_triangle_free_thm` (`Erdos149/Seven.lean`), `regular_reduction_thm`
(`Erdos149/Components.lean`), `six_irregular_thm` (`Erdos149/Order.lean`), `girth_component_thm`
and `six_girth_thm` (`Erdos149/Girth.lean`), `six_no_triangle_thm` and `six_triangle_free_thm`
(`Erdos149/Square.lean`), `spoke_complete_thm`, `triangle_component_thm` and `fan_exists_thm`
(`Erdos149/Triangle.lean`), `uniform_bound_thm` and `degree_eight_thm`
(`Erdos149/Uniform.lean`, version 0.4.0), `girth_five_bound_thm`
(`Erdos149/GirthFive.lean`, version 0.5.0), and `triangle_free_bound_thm`
(`Erdos149/TriangleFreeLinear.lean`, version 0.5.0). The thirty-one proof modules run from
`Erdos149/Pinned.lean` to `Erdos149/TriangleFreeLinear.lean`; `Erdos149/Seven.lean` is the module added in
version 0.3.0 and `Erdos149/Colour.lean`, `Erdos149/RootSlack.lean`, `Erdos149/SquareUniform.lean`,
`Erdos149/TriangleUniform.lean` and `Erdos149/Uniform.lean` are the modules added in version 0.4.0;
`Erdos149/Chromatic.lean`, `Erdos149/GirthFive.lean`, `Erdos149/RootSlack2.lean`,
`Erdos149/Transversal2.lean` and `Erdos149/TriangleFreeLinear.lean` are the modules added in
version 0.5.0. The statements
are the same as in `Challenge.lean`, in the same `variable` contexts, and the definitions they
mention (`SimpleGraph.StronglyIndependent`, `SimpleGraph.IsStrongEdgeColoring`,
`SimpleGraph.strongChromaticIndex`, `Good`, `localEdges`, `RegularSet`, `NoTri`, `NoSquare`, `Fan`,
`outside`, `remote`, `wings` and `PairDK`) are those of the files whose text `Challenge.lean`
copies. There is no `sorry`, `admit` or `native_decide` in this file or in anything it imports,
and the seventeen theorems depend only on `propext`, `Classical.choice` and `Quot.sound`
(`scripts/lean_gate.py` checks this out of band).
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

/-- **Reduction to regular components**: for a graph of maximum degree at most `d ≥ 2`, if
`(2d - 3)d < k` and every `d`-regular connected component has a good `k`-edge-colouring, then
`G.strongChromaticIndex ≤ k`. Applied at `(d, k) = (6, 56)`, at `(7, 79)` and at `(d, k) = (d, 2d² − 2d − 6)` for every
`d ≥ 8`. -/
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

/-- **Girth at least five**: a `d`-regular component (`d ≥ 3`) of a graph of maximum degree at
most `d`, with no triangle and no `4`-cycle, is `k`-edge-colourable when `(2d - 3)d + 1 < k` and
`(d-1)(d-1) + (d-1)d + 1 ≤ k`. Applied at `(d, k) = (6, 56)`, at `(7, 79)` and at `(d, k) = (d, 2d² − 2d − 6)` for every
`d ≥ 8`. -/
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
with the wings of `T` have a good `k`-edge-colouring. A statement about one component, used at
`(6, 56)` and at `(7, 79)`. -/
theorem spoke_complete (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (remote C T ∪ wings G T) c :=
  spoke_complete_thm H dk

/-- **Triangle component**: a `d`-regular component of a graph of maximum degree at most `d ≥ 6`
that contains a triangle, with `(d, k) ∈ {(6, 56), (7, 79)}`, is `k`-edge-colourable. A statement
about one component, used at `(6, 56)` and at `(7, 79)`. -/
theorem triangle_component (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (localEdges C) c :=
  triangle_component_thm H dk

/-- **Fan existence**: a `d`-regular component (`d ≥ 6`) of a graph of maximum degree at most `d`
that contains a triangle contains a triangle `T` with `Fan C d T`. -/
theorem fan_exists (hd : G.maxDegree ≤ d) (lo : 6 ≤ d)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d) (tri : ¬ NoTri C) :
    ∃ T, Fan C d T :=
  fan_exists_thm hd lo reg tri

end Triangle

section SevenComponents

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent}

/-- **Triangle-free `7`-regular component**: it is `79`-edge-colourable. -/
theorem seven_no_triangle (hd : G.maxDegree ≤ 7)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = 7)
    (tri : NoTri C) : ∃ c : Sym2 V → Fin 79, Good G (localEdges C) c :=
  seven_no_triangle_thm hd reg tri

/-- A graph of maximum degree at most `7` whose components are triangle-free has strong
chromatic index at most `79`. -/
theorem seven_triangle_free (hd : G.maxDegree ≤ 7) (h : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 79 :=
  seven_triangle_free_thm hd h

end SevenComponents

section Seven

/-- **Strong chromatic index at most 79**: every finite simple graph of maximum degree at most
`7` has strong chromatic index at most `79`. -/
theorem degree_seven (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 7) : G.strongChromaticIndex ≤ 79 :=
  degree_seven_thm V G hd

end Seven

section Uniform

/-- **A uniform bound for every maximum degree `d ≥ 8`**: every finite simple graph of maximum
degree at most `d` has strong chromatic index at most `2d² - 2d - 6` (`106` at `d = 8`). -/
theorem uniform_bound (d : ℕ) (hd : 8 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ d) : G.strongChromaticIndex ≤ 2*d*d - 2*d - 6 :=
  uniform_bound_thm d hd V G h

/-- **Strong chromatic index at most 106**: every finite simple graph of maximum degree at most
`8` has strong chromatic index at most `106`. -/
theorem degree_eight (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 8) : G.strongChromaticIndex ≤ 106 :=
  degree_eight_thm V G hd

end Uniform

section GirthFive

/-- **Girth at least five, global form**: every finite simple graph of maximum degree at most
`d` (`d ≥ 3`) whose connected components contain no triangle and no `4`-cycle has strong
chromatic index at most `2d² - 3d + 2`. -/
theorem girth_five_bound (d : ℕ) (hd : 3 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ d)
    (girth : ∀ C : G.ConnectedComponent, NoTri C ∧ NoSquare C) :
    G.strongChromaticIndex ≤ 2*d*d - 3*d + 2 :=
  girth_five_bound_thm d hd V G h girth

end GirthFive

section TriangleFree

/-- **A linear bound for triangle-free graphs**: for every integer `d ≥ 5`, every finite simple
triangle-free graph of maximum degree at most `d` has strong chromatic index at most
`2d² - 3d + 3`. -/
theorem triangle_free_bound (d : ℕ) (hd : 5 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ d) (tri : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 2*d*d - 3*d + 3 :=
  triangle_free_bound_thm d hd V G h tri

end TriangleFree

end Erdos149

end
