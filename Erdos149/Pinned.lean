/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

/-!
# Pinned (Erdős Problem #149)

The upstream definitions `SimpleGraph.StronglyIndependent`, `SimpleGraph.IsStrongEdgeColoring` and
`SimpleGraph.strongChromaticIndex`, copied word for word from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean` of
google-deepmind/formal-conjectures at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (see
`NOTICE` and `scripts/check_upstream.py`). `Challenge.lean` repeats the three definitions.
-/

@[expose] public section

-- StrongEdgeColouring.lean at ecc6eb8fff91580c0a16ad135adae1d1323b2c35
open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Two edges `e` and `f` (given as unordered pairs) are *strongly independent* in `G` if no
endpoint of `e` equals or is adjacent to an endpoint of `f`. -/
def StronglyIndependent (e f : Sym2 V) : Prop :=
  ∀ u ∈ e, ∀ v ∈ f, u ≠ v ∧ ¬ G.Adj u v

/-- A colouring of the edges of `G` with `k` colours is a *strong edge colouring* if any two
distinct edges of the same colour are strongly independent. Equivalently, each colour class
induces a union of vertex-disjoint edges. -/
def IsStrongEdgeColoring {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → c e = c f → G.StronglyIndependent e.1 f.1

/-- The *strong chromatic index* `sq(G)`: the least number of colours in a strong edge
colouring of `G`. -/
noncomputable def strongChromaticIndex : ℕ :=
  sInf {k : ℕ | ∃ c : G.edgeSet → Fin k, G.IsStrongEdgeColoring c}
end SimpleGraph

end
