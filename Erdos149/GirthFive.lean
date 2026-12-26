module

public import Erdos149.Girth
public import Mathlib.Tactic

/-!
# GirthFive (Erdős Problem #149)

`girth_five_bound_thm`, the public theorem `Erdos149.girth_five_bound` of `Solution.lean`:
every finite simple graph of maximum degree at most `d` (`d ≥ 3`) whose components have no
triangle and no `4`-cycle has strong chromatic index at most `2d² - 3d + 2`.

This is the global form of the internal stage `Erdos149.girth_component`: the component
theorem is applied under `Erdos149.regular_reduction`. The argument is the independent
root-and-transversal argument of `Girth.lean`; it is not taken from Zang's preprint, although
Zang states the same bound `2Δ² - 3Δ + 2` for graphs of girth at least `5`.
-/

@[expose] public section

namespace Erdos149

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- **Girth at least five, global form.** Every finite simple graph of maximum degree at most
`d` (`d ≥ 3`) whose connected components contain no triangle and no `4`-cycle has strong
chromatic index at most `2d² - 3d + 2`. -/
theorem girth_five_bound_thm (d : ℕ) (hd : 3 ≤ d) (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.maxDegree ≤ d)
    (girth : ∀ C : G.ConnectedComponent, NoTri C ∧ NoSquare C) :
    G.strongChromaticIndex ≤ 2*d*d - 3*d + 2 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have hsub : k + 3 - 1 = k + 2 := by omega
  have hsub2 : 2 * (k + 3) - 3 = 2 * k + 3 := by omega
  have hroom : (2*d-3)*d + 1 < 2*d*d - 3*d + 2 := by
    rw [hk, hsub2]
    ring_nf
    omega
  have hbound : (d-1)*(d-1) + (d-1)*d + 1 ≤ 2*d*d - 3*d + 2 := by
    rw [hk, hsub]
    ring_nf
    omega
  have hroom' : (2*d-3)*d < 2*d*d - 3*d + 2 := by
    rw [hk, hsub2]
    ring_nf
    omega
  exact regular_reduction_thm h (by omega) hroom' (fun C reg =>
    girth_component_thm h (by omega) hroom hbound reg (girth C).1 (girth C).2)

end Erdos149

end
