module

public import Erdos149.Transversal2

/-!
# TriangleFreeLinear (Erdős Problem #149)

`triangle_free_component_thm` and `triangle_free_bound_thm`: every finite simple triangle-free
graph of maximum degree at most `d`, `d ≥ 5`, has strong chromatic index at most `2d² - 3d + 3`.

Unlike `Girth.girth_component_thm` and `SquareUniform.square_component_uniform`, no girth or
`4`-cycle hypothesis is needed: at any root, the double transversal of the private branch parts
(`Transversal2.double_transversal`) meets the savings condition of `RootSlack2.regular_root_slack2`
with slack `1`, and the interior is coloured by the rooted scheme with a 2-matching.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d : ℕ}

/-- The spoke budget: `(d-1)² + (d-1)d + 2` is at most `2d² - 3d + 3` (for `d ≥ 2`). -/
lemma tf_budget (d : ℕ) (lo : 2 ≤ d) : (d-1)*(d-1) + (d-1)*d + 1 + 1 ≤ 2*d*d - 3*d + 3 := by
  have hdd : 2 * d ≤ d * d := Nat.mul_le_mul_right d lo
  have e1 : (d-1)*d = d*d - d := by rw [Nat.sub_mul, Nat.one_mul]
  have e2 : (d-1)*(d-1) = (d-1)*d - (d-1) := by rw [Nat.mul_sub, Nat.mul_one]
  have hd2 : 2 * d * d = 2 * (d * d) := Nat.mul_assoc 2 d d
  rw [e2, e1]
  omega

/-- **Every triangle-free `d`-regular component, `d ≥ 5`.** A `d`-regular connected component
with no triangle is `(2d² - 3d + 3)`-edge-colourable. -/
theorem triangle_free_component_thm (hd : G.maxDegree ≤ d) (lo : 5 ≤ d)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d) (tri : NoTri C) :
    ∃ c : Sym2 V → Fin (2*d*d - 3*d + 3), Good G (localEdges C) c := by
  classical
  obtain ⟨v, cv⟩ : ∃ v, G.connectedComponentMk v = C := C.ind (fun u => ⟨u, rfl⟩)
  obtain ⟨P, c, t, hnear, hmatch, hgood, htp, ht2, himg, hsav⟩ :=
    double_transversal (C := C) (d := d) lo reg cv tri le_rfl
  have h1 : (d-1)*(d-1) + (d-1)*d + 1 + 1 ≤ 2*d*d - 3*d + 3 := tf_budget d (by omega)
  have h2 : (2*d-3)*d + 2 < 2*d*d - 3*d + 3 := by
    rw [Nat.sub_mul]
    omega
  exact regular_root_slack2 hd (by omega) h2 h1 reg cv hnear hmatch hgood hsav

theorem triangle_free_bound_of (hd : G.maxDegree ≤ d) (lo : 5 ≤ d)
    (h : ∀ C : G.ConnectedComponent, NoTri C) : G.strongChromaticIndex ≤ 2*d*d - 3*d + 3 := by
  classical
  have room : (2*d-3)*d < 2*d*d - 3*d + 3 := by
    rw [Nat.sub_mul]
    omega
  exact regular_reduction_thm hd (by omega) room
    (fun C hreg => triangle_free_component_thm hd lo hreg (h C))

/-- **A linear bound for triangle-free graphs.** Every finite simple triangle-free graph of
maximum degree at most `d`, `d ≥ 5`, has strong chromatic index at most `2d² - 3d + 3`. -/
theorem triangle_free_bound_thm (d : ℕ) (hd : 5 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ d) (tri : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 2*d*d - 3*d + 3 := by
  classical
  exact triangle_free_bound_of h hd tri

end Erdos149

end
