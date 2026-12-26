module

public import Solution

/-!
Out-of-band statement check: confirms in the Lean kernel that `Erdos149.degree_six` (declared in
`Solution.lean` from `degree_six_thm`), `Erdos149.degree_seven` (declared in `Solution.lean` from
`degree_seven_thm`), `Erdos149.uniform_bound` (declared in `Solution.lean` from
`uniform_bound_thm`) and `Erdos149.degree_eight` (declared in `Solution.lean` from
`degree_eight_thm`) are theorems whose types are definitionally equal to the exact unrestricted
strong chromatic index statements at maximum degree at most 6, at most 7, at most 8, uniformly
at most `2d² − 2d − 6` for every maximum degree `d ≥ 8`, and (from version 0.5.0)
`Erdos149.girth_five_bound` and `Erdos149.triangle_free_bound` are theorems whose types are
definitionally equal to the girth-at-least-five bound `2d² − 3d + 2` (`d ≥ 3`) and the
triangle-free bound `2d² − 3d + 3` (`d ≥ 5`):

  `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],`
  `  G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56`

  `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],`
  `  G.maxDegree ≤ 7 → G.strongChromaticIndex ≤ 79`

  `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],`
  `  G.maxDegree ≤ 8 → G.strongChromaticIndex ≤ 106`

  `∀ (d : ℕ) (hd : 8 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],`
  `  G.maxDegree ≤ d → G.strongChromaticIndex ≤ 2*d*d - 2*d - 6`

  `∀ (d : ℕ), 5 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],`
  `  G.maxDegree ≤ d → (∀ C : G.ConnectedComponent, Erdos149.NoTri C) → G.strongChromaticIndex ≤ 2*d*d - 3*d + 3`

The check is made by declarations that the kernel has to accept (not by reading `#print axioms`
output or by a meta-level `isDefEq`), and `#print axioms` lists the axioms each theorem depends on
(all six depend on `propext`, `Classical.choice` and `Quot.sound` only).
Run with `lake env lean scripts/lean/CheckStatement.lean` after `lake build Solution`.
-/

/-- The expected statements, written out independently of `Solution.lean` and of
`Challenge.lean`. -/
private def expectedStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56

private def expectedStatementSeven : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 7 → G.strongChromaticIndex ≤ 79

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

-- The same two checks for `Erdos149.degree_seven` (declared in `Solution.lean` from
-- `degree_seven_thm`): the exact unrestricted Δ ≤ 7 statement.

-- Direct kernel check: the stored kernel type of `Erdos149.degree_seven` is definitionally equal
-- to the unfolded `expectedStatementSeven`.
private example : expectedStatementSeven := Erdos149.degree_seven

-- The same check with the statement spelled out again, so that it does not go through the
-- unfolding of `expectedStatementSeven`.
private example :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 7 → G.strongChromaticIndex ≤ 79 :=
  Erdos149.degree_seven

-- The axioms the theorem depends on: must be a subset of propext, Classical.choice, Quot.sound.
#print axioms Erdos149.degree_seven

-- The same checks for `Erdos149.uniform_bound` (declared in `Solution.lean` from
-- `uniform_bound_thm`): the uniform statement for every maximum degree `d ≥ 8`.

private def expectedStatementUniform : Prop :=
  ∀ (d : ℕ), 8 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d → G.strongChromaticIndex ≤ 2 * d * d - 2 * d - 6

private example : expectedStatementUniform :=
  fun (d : ℕ) (hd : 8 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.maxDegree ≤ d) => Erdos149.uniform_bound d hd V G h

private example :
    ∀ (d : ℕ) (_hd : 8 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ d → G.strongChromaticIndex ≤ 2*d*d - 2*d - 6 :=
  Erdos149.uniform_bound

#print axioms Erdos149.uniform_bound

-- The same checks for `Erdos149.girth_five_bound` (declared in `Solution.lean` from
-- `girth_five_bound_thm`): the girth-at-least-five statement for every maximum degree `d ≥ 3`.

private def expectedStatementGirthFive : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d → (∀ C : G.ConnectedComponent, Erdos149.NoTri C ∧ Erdos149.NoSquare C) →
    G.strongChromaticIndex ≤ 2 * d * d - 3 * d + 2

private example : expectedStatementGirthFive :=
  fun (d : ℕ) (hd : 3 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.maxDegree ≤ d)
    (girth : ∀ C : G.ConnectedComponent, Erdos149.NoTri C ∧ Erdos149.NoSquare C) =>
    Erdos149.girth_five_bound d hd V G h girth

private example :
    ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ d → (∀ C : G.ConnectedComponent, Erdos149.NoTri C ∧ Erdos149.NoSquare C) →
      G.strongChromaticIndex ≤ 2 * d * d - 3 * d + 2 :=
  fun (d : ℕ) (hd : 3 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.maxDegree ≤ d)
    (girth : ∀ C : G.ConnectedComponent, Erdos149.NoTri C ∧ Erdos149.NoSquare C) =>
    Erdos149.girth_five_bound d hd V G h girth

#print axioms Erdos149.girth_five_bound

-- The same checks for `Erdos149.degree_eight`: the exact unrestricted Δ ≤ 8 statement.

private def expectedStatementEight : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 8 → G.strongChromaticIndex ≤ 106

private example : expectedStatementEight := Erdos149.degree_eight

private example :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 8 → G.strongChromaticIndex ≤ 106 :=
  Erdos149.degree_eight

#print axioms Erdos149.degree_eight

-- The same checks for `Erdos149.triangle_free_bound` (declared in `Solution.lean` from
-- `triangle_free_bound_thm`): the triangle-free statement for every maximum degree `d ≥ 5`.

private def expectedStatementTriangleFree : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ d → (∀ C : G.ConnectedComponent, Erdos149.NoTri C) →
    G.strongChromaticIndex ≤ 2 * d * d - 3 * d + 3

private example : expectedStatementTriangleFree :=
  fun (d : ℕ) (hd : 5 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.maxDegree ≤ d) (tri : ∀ C : G.ConnectedComponent, Erdos149.NoTri C) =>
    Erdos149.triangle_free_bound d hd V G h tri

private example :
    ∀ (d : ℕ), 5 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ d → (∀ C : G.ConnectedComponent, Erdos149.NoTri C) →
      G.strongChromaticIndex ≤ 2 * d * d - 3 * d + 3 :=
  fun (d : ℕ) (hd : 5 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.maxDegree ≤ d) (tri : ∀ C : G.ConnectedComponent, Erdos149.NoTri C) =>
    Erdos149.triangle_free_bound d hd V G h tri

#print axioms Erdos149.triangle_free_bound
