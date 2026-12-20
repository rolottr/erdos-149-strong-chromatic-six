import Erdos149.Triangle
namespace Erdos149
open SimpleGraph

theorem degree_six (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 6) : G.strongChromaticIndex ≤ 56 := by
  classical
  refine regular_reduction hd (by decide) (by decide) ?_
  intro C reg
  by_cases tri : NoTri C
  · exact six_no_triangle hd reg tri
  obtain ⟨T,h⟩ := fan_exists hd le_rfl reg tri
  exact triangle_component h (Or.inl ⟨rfl,rfl⟩)
end Erdos149
