import Erdos149.Six
import Lean

/-!
Out-of-band statement check: confirms that `Erdos149.degree_six` is a theorem whose
kernel type is definitionally equal to the exact unrestricted Δ ≤ 6 strong chromatic
index statement:

  `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],`
  `  G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56`
-/

open Lean Meta

private def expectedStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56

-- Direct kernel check: Erdos149.degree_six inhabits expectedStatement verbatim.
private example : expectedStatement := Erdos149.degree_six

-- Bidirectional definitional-equality check on the compiled kernel declaration.
#eval show MetaM Unit from do
  let env ← getEnv
  let some (.thmInfo decl) := env.find? ``Erdos149.degree_six
    | throwError "Erdos149.degree_six is missing or not a theorem"
  let some (.defnInfo exp) := env.find? ``expectedStatement
    | throwError "expectedStatement missing"
  unless ← isDefEq decl.type exp.value do
    throwError "Type mismatch!\n  actual:   {decl.type}\n  expected: {exp.value}"
  IO.println "STATEMENT_TYPE_CHECK: PASS (Erdos149.degree_six is definitionally equal to expectedStatement)"
