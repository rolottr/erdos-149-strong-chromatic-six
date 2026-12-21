module

public import Erdos149.Triangle

/-!
# Six (Erdős Problem #149)

`degree_six_thm`, the public theorem `Erdos149.degree_six` of `Solution.lean`: every
finite simple graph of maximum degree at most `6` has strong chromatic index at most `56`.
-/

@[expose] public section

namespace Erdos149
open SimpleGraph

theorem degree_six_thm (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 6) : G.strongChromaticIndex ≤ 56 := by
  classical
  refine regular_reduction_thm hd (by decide) (by decide) ?_
  intro C reg
  by_cases tri : NoTri C
  · exact six_no_triangle_thm hd reg tri
  obtain ⟨T,h⟩ := fan_exists_thm hd le_rfl reg tri
  exact triangle_component_thm h (Or.inl ⟨rfl,rfl⟩)
end Erdos149

end
