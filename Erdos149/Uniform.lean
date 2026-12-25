module

public import Erdos149.SquareUniform
public import Erdos149.TriangleUniform

/-!
# Uniform (Erdős Problem #149)

`uniform_component`, `uniform_bound_thm` and `degree_eight_thm`: every finite simple graph of
maximum degree at most `d` has strong chromatic index at most `2d² - 2d - 6`, for every `d ≥ 8`
(`106` at `d = 8`).

A component that is not `d`-regular is handled by `Components.regular_reduction_thm`, a `d`-regular
one by `Girth.girth_component_thm` (no triangle and no `4`-cycle), `SquareUniform
.square_component_uniform` (no triangle and a `4`-cycle) or `TriangleUniform
.triangle_component_uniform` (a triangle).
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d : ℕ}

/-- **Every `d`-regular component, `d ≥ 8`.** A `d`-regular connected component of a graph of
maximum degree at most `d` is `(2d² - 2d - 6)`-edge-colourable. -/
theorem uniform_component (hd : G.maxDegree ≤ d) (lo : 8 ≤ d)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d) :
    ∃ c : Sym2 V → Fin (2*d*d - 2*d - 6), Good G (localEdges C) c := by
  by_cases tri : NoTri C
  · by_cases sq : NoSquare C
    · exact girth_component_thm hd (by omega) (budget_room lo) (by
        have := budget_bound lo; omega) reg tri sq
    · exact square_component_uniform hd lo reg tri sq
  · obtain ⟨T, h⟩ := fan_exists_thm hd (by omega) reg tri
    exact triangle_component_uniform h lo rfl

/-- **A uniform bound for every maximum degree `d ≥ 8`.** Every finite simple graph of maximum
degree at most `d` has strong chromatic index at most `2d² - 2d - 6`. -/
theorem uniform_bound_thm (d : ℕ) (hd : 8 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ d) : G.strongChromaticIndex ≤ 2*d*d - 2*d - 6 := by
  classical
  have room : (2*d-3)*d < 2*d*d - 2*d - 6 := by have := budget_room hd; omega
  exact regular_reduction_thm h (by omega) room (fun C reg => uniform_component h hd reg)

/-- **Degree `8`.** Every finite simple graph of maximum degree at most `8` has strong chromatic
index at most `106`. -/
theorem degree_eight_thm (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 8) : G.strongChromaticIndex ≤ 106 := uniform_bound_thm 8 (by decide) V G hd
end Erdos149

end
