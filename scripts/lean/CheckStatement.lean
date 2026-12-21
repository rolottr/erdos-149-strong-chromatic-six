module

public import Solution

/-!
Out-of-band statement check: confirms in the Lean kernel that `Erdos149.degree_six` (declared in
`Solution.lean` from `degree_six_thm`) is a theorem whose type is definitionally equal to the exact
unrestricted Δ ≤ 6 strong chromatic index statement:

  `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],`
  `  G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56`

The check is made by declarations that the kernel has to accept (not by reading `#print axioms`
output or by a meta-level `isDefEq`), and `#print axioms` lists the axioms the theorem depends on.
Run with `lake env lean scripts/lean/CheckStatement.lean` after `lake build Solution`.
-/

/-- The expected statement, written out independently of `Solution.lean` and of `Challenge.lean`. -/
private def expectedStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56

-- Direct kernel check: the stored kernel type of `Erdos149.degree_six` is definitionally equal to
-- the unfolded `expectedStatement`.
private example : expectedStatement := Erdos149.degree_six

-- The same check with the statement spelled out again, so that it does not go through the
-- unfolding of `expectedStatement`.
private example :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56 :=
  Erdos149.degree_six

-- The axioms the theorem depends on: must be a subset of propext, Classical.choice, Quot.sound.
#print axioms Erdos149.degree_six
