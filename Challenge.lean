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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Challenge: Erdős Problem #149 — strong chromatic index at most 56 (Δ ≤ 6), 79 (Δ ≤ 7), 2d² − 2d − 6 for every `d ≥ 8`, 2d² − 3d + 2 for girth at least 5 (`d ≥ 3`), and 2d² − 3d + 3 for every triangle-free graph with `d ≥ 5`

[Erdős Problem #149](https://www.erdosproblems.com/149) is the Erdős–Nešetřil conjecture that every
finite simple graph `G` satisfies `G.strongChromaticIndex ≤ 5 / 4 * Δ(G)²` when the maximum degree
`Δ(G)` is even (hence `≤ 45` at `Δ = 6`) and `≤ (5Δ(G)² - 2Δ(G) + 1) / 4` when it is odd (hence
`≤ 58` at `Δ = 7`). The conjecture is open and is **not** claimed here. Its definitions
`SimpleGraph.StronglyIndependent`, `SimpleGraph.IsStrongEdgeColoring` and
`SimpleGraph.strongChromaticIndex` come from
[`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean)
of google-deepmind/formal-conjectures (commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), and the
cubic case `Erdos149.erdos_149.variants.max_degree_le_three` in
[`FormalConjectures/ErdosProblems/149.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/149.lean)
has the exact quantification `(V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG :
G.maxDegree ≤ 3) : G.strongChromaticIndex ≤ 10` that `Erdos149.degree_six` below uses with `6`
and `56`, `Erdos149.degree_seven` with `7` and `79`, and `Erdos149.degree_eight` with `8` and
`106`; `Erdos149.uniform_bound` is the same quantification with a general maximum degree `d ≥ 8`
in place of `3` and the bound `2d² − 2d − 6` in place of `10`.

This file states seventeen results of the repository; each is left as a `sorry` here and proved in
`Solution.lean`. The definitions they mention are copied word for word from the project files
(`Erdos149/Pinned.lean`, `Greedy.lean`, `Components.lean`, `Order.lean`, `Paint.lean`,
`Fan.lean`, `Selective.lean`), each inside the `variable` context of its source file, so that this
file depends on Mathlib only (the same imports as those files).

| Declaration | Meaning |
|---|---|
| `Erdos149.degree_six` | every finite simple graph of maximum degree at most `6` has strong chromatic index at most `56` |
| `Erdos149.regular_reduction` | for a graph of maximum degree at most `d ≥ 2` with `(2d - 3)d < k`, it suffices to strongly `k`-edge-colour every `d`-regular connected component; applied at `(d, k) = (6, 56)` by `Erdos149.degree_six`, at `(7, 79)` by `Erdos149.degree_seven` and at `(d, 2d² − 2d − 6)` for every `d ≥ 8` by `Erdos149.uniform_bound` |
| `Erdos149.six_irregular` | a graph of maximum degree at most `6` with no `6`-regular vertex set has strong chromatic index at most `56` |
| `Erdos149.six_girth` | a graph of maximum degree at most `6` whose components have no triangle and no `4`-cycle has strong chromatic index at most `56` |
| `Erdos149.girth_component` | a `d`-regular component (`d ≥ 3`) of a graph of maximum degree at most `d`, with no triangle and no `4`-cycle, is `k`-edge-colourable when `(2d - 3)d + 1 < k` and `(d-1)(d-1) + (d-1)d + 1 ≤ k`; applied at `(d, k) = (6, 56)`, at `(7, 79)` and at `(d, 2d² − 2d − 6)` for every `d ≥ 8` |
| `Erdos149.girth_five_bound` | every finite simple graph of maximum degree at most `d` (`d ≥ 3`) whose components have no triangle and no `4`-cycle has strong chromatic index at most `2d² − 3d + 2` (the global form of `Erdos149.girth_component`) |
| `Erdos149.six_no_triangle` | a triangle-free `6`-regular component is `56`-edge-colourable |
| `Erdos149.six_triangle_free` | a graph of maximum degree at most `6` whose components are triangle-free has strong chromatic index at most `56` |
| `Erdos149.fan_exists` | a `d`-regular component of a graph of maximum degree at most `d ≥ 6` that contains a triangle contains a triangle `T` with `Fan C d T` |
| `Erdos149.spoke_complete` | for such a fan and `(d, k) ∈ {(6, 56), (7, 79)}`, the remote edges together with the wings of `T` are `k`-edge-colourable (a statement about one component; used at `(6, 56)` and at `(7, 79)`) |
| `Erdos149.triangle_component` | a `d`-regular component of a graph of maximum degree at most `d ≥ 6` that contains a triangle, with `(d, k) ∈ {(6, 56), (7, 79)}`, is `k`-edge-colourable (a statement about one component; used at `(6, 56)` and at `(7, 79)`) |
| `Erdos149.seven_no_triangle` | a triangle-free `7`-regular component is `79`-edge-colourable |
| `Erdos149.seven_triangle_free` | a graph of maximum degree at most `7` whose components are triangle-free has strong chromatic index at most `79` |
| `Erdos149.triangle_free_bound` | every finite simple graph of maximum degree at most `d` whose components are triangle-free (`d ≥ 5`) has strong chromatic index at most `2d² − 3d + 3` (version 0.5.0; a bound for triangle-free graphs only) |
| `Erdos149.degree_seven` | every finite simple graph of maximum degree at most `7` has strong chromatic index at most `79` |
| `Erdos149.uniform_bound` | for every integer `d ≥ 8`, every finite simple graph of maximum degree at most `d` has strong chromatic index at most `2d² − 2d − 6` |
| `Erdos149.degree_eight` | every finite simple graph of maximum degree at most `8` has strong chromatic index at most `106` |
-/

@[expose] public section

/-! ## The upstream definitions, verbatim from `Erdos149/Pinned.lean` -/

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

namespace Erdos149

open Finset SimpleGraph

/-! ## Verbatim from `Erdos149/Greedy.lean` -/

section Greedy

variable {V : Type} {G : SimpleGraph V} {s : Finset (Sym2 V)} {k : ℕ}

open scoped Classical in
/-- A partial colouring `c` of the edge set `s` is good if any two distinct edges of `s` with the
same colour are strongly independent in `G`. -/
def Good (G : SimpleGraph V) (s : Finset (Sym2 V)) (c : Sym2 V → Fin k) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → c e = c f → G.StronglyIndependent e f

end Greedy

/-! ## Verbatim from `Erdos149/Components.lean` -/

section Components

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d k : ℕ}

open scoped Classical in
/-- The edges of the connected component `C`. -/
noncomputable def localEdges (C : G.ConnectedComponent) :=
  G.edgeFinset.filter fun e => ∀ x ∈ e, G.connectedComponentMk x = C

/-- **Reduction to regular components**: for a graph of maximum degree at most `d ≥ 2`, if
`(2d - 3)d < k` and every `d`-regular connected component has a good `k`-edge-colouring, then
`G.strongChromaticIndex ≤ k`. Applied at `(d, k) = (6, 56)`, at `(7, 79)` and at `(d, k) = (d, 2d² − 2d − 6)` for every
`d ≥ 8`. -/
theorem regular_reduction (hd : G.maxDegree ≤ d) (lo : 2 ≤ d) (room : (2*d-3)*d < k)
    (solve : ∀ C : G.ConnectedComponent, (∀ x, G.connectedComponentMk x = C → G.degree x = d) →
      ∃ c : Sym2 V → Fin k, Good G (localEdges C) c) : G.strongChromaticIndex ≤ k := by
  sorry

end Components

/-! ## Verbatim from `Erdos149/Order.lean` -/

section Order

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {E P : Finset (Sym2 V)} {d k m : ℕ}

/-- A nonempty `d`-regular vertex set closed under adjacency. -/
def RegularSet (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (T : Set V) : Prop :=
  T.Nonempty ∧ (∀ x ∈ T, G.degree x = d) ∧ ∀ x ∈ T, ∀ u, G.Adj x u → u ∈ T

/-- **No regular component**: a graph of maximum degree at most `6` with no `6`-regular vertex
set has strong chromatic index at most `56`. -/
theorem six_irregular (hd : G.maxDegree ≤ 6) (irr : ∀ T, ¬ RegularSet G 6 T) :
    G.strongChromaticIndex ≤ 56 := by
  sorry

end Order

/-! ## Verbatim from `Erdos149/Paint.lean` -/

section Paint

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {v : V} {J : Finset V} {f : V → V}

/-- The component `C` contains no triangle. -/
def NoTri (C : G.ConnectedComponent) : Prop :=
  ∀ a, G.connectedComponentMk a = C → ∀ x y, G.Adj a x → G.Adj a y → ¬ G.Adj x y

/-- The component `C` contains no `4`-cycle. -/
def NoSquare (C : G.ConnectedComponent) : Prop :=
  ∀ a, G.connectedComponentMk a = C → ∀ b, a ≠ b → ∀ x y, G.Adj a x → G.Adj b x →
    G.Adj a y → G.Adj b y → x = y

end Paint

/-! ## Verbatim from `Erdos149/Girth.lean` -/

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
    ∃ b : Sym2 V → Fin k, Good G (localEdges C) b := by
  sorry

/-- A graph of maximum degree at most `6` whose components have no triangle and no `4`-cycle
has strong chromatic index at most `56`. -/
theorem six_girth (hd : G.maxDegree ≤ 6)
    (h : ∀ C : G.ConnectedComponent, NoTri C ∧ NoSquare C) : G.strongChromaticIndex ≤ 56 := by
  sorry

end Girth

/-! ## Verbatim from `Erdos149/Square.lean` -/

section Square

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k r : ℕ} {v : V}

/-- **Triangle-free `6`-regular component**: it is `56`-edge-colourable. -/
theorem six_no_triangle (hd : G.maxDegree ≤ 6)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = 6)
    (tri : NoTri C) : ∃ c : Sym2 V → Fin 56, Good G (localEdges C) c := by
  sorry

/-- A graph of maximum degree at most `6` whose components are triangle-free has strong
chromatic index at most `56`. -/
theorem six_triangle_free (hd : G.maxDegree ≤ 6) (h : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 56 := by
  sorry

end Square

/-! ## Verbatim from `Erdos149/Fan.lean` -/

section Fan

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

/-- A triangle `T` in a `d`-regular component `C` of a graph of maximum degree at most `d`,
`d ≥ 6`. -/
structure Fan (C : G.ConnectedComponent) (d : ℕ) (T : Finset V) : Prop where
  hd : G.maxDegree ≤ d
  lo : 6 ≤ d
  reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d
  ct : ∀ a ∈ T, G.connectedComponentMk a = C
  sz : T.card = 3
  clique : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b

/-- The neighbours of `a` outside `T`. -/
def outside (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (a : V) :=
  G.neighborFinset a \ T

/-- The edges of `C` that avoid `T`. -/
noncomputable def remote (C : G.ConnectedComponent) (T : Finset V) :=
  (localEdges C).filter fun e => ∀ a ∈ T, a ∉ e

/-- The edges from `T` to its outside neighbours. -/
def wings (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  T.biUnion fun a => (outside G T a).image (fun x => s(a,x))

end Fan

/-! ## Verbatim from `Erdos149/Selective.lean` -/

section Selective

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

/-- The two degree–palette pairs the triangle argument covers. -/
def PairDK (d k : ℕ) := (d = 6 ∧ k = 56) ∨ (d = 7 ∧ k = 79)

end Selective

/-! ## Verbatim from `Erdos149/Triangle.lean` -/

section Triangle

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

/-- **Wings complete**: for a fan and `(d, k) ∈ {(6, 56), (7, 79)}`, the remote edges together
with the wings of `T` have a good `k`-edge-colouring. A statement about one component, used at
`(6, 56)` and at `(7, 79)`. -/
theorem spoke_complete (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (remote C T ∪ wings G T) c := by
  sorry

/-- **Triangle component**: a `d`-regular component of a graph of maximum degree at most `d ≥ 6`
that contains a triangle, with `(d, k) ∈ {(6, 56), (7, 79)}`, is `k`-edge-colourable. A statement
about one component, used at `(6, 56)` and at `(7, 79)`. -/
theorem triangle_component (H : Fan C d T) (dk : PairDK d k) :
    ∃ c : Sym2 V → Fin k, Good G (localEdges C) c := by
  sorry

/-- **Fan existence**: a `d`-regular component (`d ≥ 6`) of a graph of maximum degree at most `d`
that contains a triangle contains a triangle `T` with `Fan C d T`. -/
theorem fan_exists (hd : G.maxDegree ≤ d) (lo : 6 ≤ d)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d) (tri : ¬ NoTri C) :
    ∃ T, Fan C d T := by
  sorry

end Triangle

/-! ## Verbatim from `Erdos149/Six.lean` -/

/-- **Strong chromatic index at most 56**: every finite simple graph of maximum degree at most
`6` has strong chromatic index at most `56`. -/
theorem degree_six (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 6) : G.strongChromaticIndex ≤ 56 := by
  sorry

/-! ## Verbatim from `Erdos149/Seven.lean` -/

section SevenComponents

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent}

/-- **Triangle-free `7`-regular component**: it is `79`-edge-colourable. -/
theorem seven_no_triangle (hd : G.maxDegree ≤ 7)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = 7)
    (tri : NoTri C) : ∃ c : Sym2 V → Fin 79, Good G (localEdges C) c := by
  sorry

/-- A graph of maximum degree at most `7` whose components are triangle-free has strong
chromatic index at most `79`. -/
theorem seven_triangle_free (hd : G.maxDegree ≤ 7) (h : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 79 := by
  sorry

end SevenComponents

/-- **Strong chromatic index at most 79**: every finite simple graph of maximum degree at most
`7` has strong chromatic index at most `79`. -/
theorem degree_seven (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 7) : G.strongChromaticIndex ≤ 79 := by
  sorry

/-! ## Verbatim from `Erdos149/Uniform.lean` -/

/-- **A uniform bound for every maximum degree `d ≥ 8`**: every finite simple graph of maximum
degree at most `d` has strong chromatic index at most `2d² - 2d - 6` (`106` at `d = 8`). -/
theorem uniform_bound (d : ℕ) (hd : 8 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ d) : G.strongChromaticIndex ≤ 2*d*d - 2*d - 6 := by
  sorry

/-- **Strong chromatic index at most 106**: every finite simple graph of maximum degree at most
`8` has strong chromatic index at most `106`. -/
theorem degree_eight (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 8) : G.strongChromaticIndex ≤ 106 := by
  sorry

/-! ## Verbatim from `Erdos149/GirthFive.lean` -/

/-- **Girth at least five, global form**: every finite simple graph of maximum degree at most
`d` (`d ≥ 3`) whose connected components contain no triangle and no `4`-cycle has strong
chromatic index at most `2d² - 3d + 2`. -/
theorem girth_five_bound (d : ℕ) (hd : 3 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ d)
    (girth : ∀ C : G.ConnectedComponent, NoTri C ∧ NoSquare C) :
    G.strongChromaticIndex ≤ 2*d*d - 3*d + 2 := by
  sorry

/-! ## Verbatim from `Erdos149/TriangleFreeLinear.lean` -/

/-- **A linear bound for triangle-free graphs**: for every integer `d ≥ 5`, every finite simple
triangle-free graph of maximum degree at most `d` has strong chromatic index at most
`2d² - 3d + 3`. -/
theorem triangle_free_bound (d : ℕ) (hd : 5 ≤ d) (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ d) (tri : ∀ C : G.ConnectedComponent, NoTri C) :
    G.strongChromaticIndex ≤ 2*d*d - 3*d + 3 := by
  sorry

end Erdos149

end
