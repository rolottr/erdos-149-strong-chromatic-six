# Strong Chromatic Index at Most 56 for All Graphs of Maximum Degree at Most 6 (Erdős Problem #149)

**Version 0.2.0.** The [Erdős–Nešetřil conjecture](https://www.erdosproblems.com/149) ([Erdős Problem #149](https://www.erdosproblems.com/149), `Erdos149.erdos_149` in `FormalConjectures/ErdosProblems/149.lean`) predicts $\chi'_s(G) \le \frac{5}{4}\Delta(G)^2$ for even maximum degree $\Delta$ (hence $\chi'_s(G) \le 45$ at $\Delta = 6$, attained by the $3$-blow-up of $C_5$). Both the conjectured bound $45$ at $\Delta = 6$ and the general Erdős–Nešetřil conjecture remain **open**.

This repository provides an independent, self-contained, **Lean 4 kernel-verified proof** (20 proof modules, 1,987 lines of pure combinatorics, plus `Challenge.lean` and `Solution.lean`; the 10 headline theorems and their backing theorems audited; standard axioms only, zero `sorry`/`admit`/`native_decide` outside the ten statement holes of `Challenge.lean`) of the unrestricted upper bound $56$ for maximum degree at most $6$:

```lean
theorem Erdos149.degree_six :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56
```

Every finite simple undirected graph $G$ with $\Delta(G) \le 6$—with **zero extra hypotheses** (no connectivity, regularity, girth, density, bipartiteness, or triangle-freeness assumptions)—admits a strong edge coloring using at most **$56$** colors. This strictly improves Runze Wang's September 2026 arXiv bound of **$57$** ([`arXiv:2609.33945`](https://arxiv.org/abs/2609.33945), which had improved $60$) and is machine-checked in Lean 4 on standard axioms only; independently, Tomás Correia's 19 December 2026 Zenodo preprint ([`zenodo:25408224`](https://zenodo.org/records/25408224), prose + Python verification suite, proof-assistant formalization pending) claims $\chi'_s(G) \le 55$ for $\Delta(G) \le 6$ (and more generally $\min(2d^2 - 3d + \mathbf{1}_{d \le 16}, \lfloor 1.91 d^2 \rfloor)$ for $d \ge 5$).

**Author:** Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr))  
**Upstream definitions:** `SimpleGraph.StronglyIndependent`, `SimpleGraph.IsStrongEdgeColoring`, and `SimpleGraph.strongChromaticIndex` in `Erdos149/Pinned.lean` match [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean) **byte-for-byte** at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (`StrongEdgeColouring.lean` SHA-256 `21028cce0983a746ef2d3ed0ef38f9c09244a551490cb5202448ec0e51f3614b`; `149.lean` SHA-256 `6f8393354fd7b2afb38b11f7e83ace1555038abb584cce67c21399407722249b`).  
**Prior work note (checked 20 December 2026):** For unrestricted graphs with $\Delta(G) \le 6$, the trivial greedy bound is $2\Delta^2 - 2\Delta + 1 = 61$, Brooks's theorem gives $60$, Runze Wang (`arXiv:2609.33945`, September 2026) proves $\chi'_s(G) \le 57$, and Tomás Correia ([`zenodo:25408224`](https://zenodo.org/records/25408224), 19 December 2026, prose preprint with Python verification suite and proof-assistant formalization listed as pending) claims $\chi'_s(G) \le 55$ at $\Delta = 6$ (as part of a general bound $\min(2d^2 - 3d + \mathbf{1}_{d \le 16}, \lfloor 191 d^2 / 100 \rfloor)$ for $d \ge 5$). Xiaolei Lu and Yong-De Feng (`arXiv:2612.00031`, November 2026) prove $\chi'_s(G) \le 45$ under the sparse-graph condition $\mathrm{mad}(G) < 26/5$, while recent asymptotic / large-$\Delta$ and $\Delta \le 4$ results address other degree regimes (see **Prior work** below).

## The problem

A *strong edge coloring* of a simple graph $G$ is an assignment of colors to $E(G)$ in which any two distinct edges of the same color are *strongly independent* (they share no endpoint, and no edge of $G$ joins an endpoint of one to an endpoint of the other; equivalently, each color class is an induced matching, or a proper vertex coloring of the square of the line graph $L(G)^2$). The *strong chromatic index* $\chi'_s(G)$ (denoted `sq(G)` or `G.strongChromaticIndex`) is the minimum number of colors in a strong edge coloring of $G$.

In [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean) (reproduced verbatim in `Erdos149/Pinned.lean`), these notions are defined as:

```lean
def StronglyIndependent (e f : Sym2 V) : Prop :=
  ∀ u ∈ e, ∀ v ∈ f, u ≠ v ∧ ¬ G.Adj u v

def IsStrongEdgeColoring {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → c e = c f → G.StronglyIndependent e.1 f.1

noncomputable def strongChromaticIndex : ℕ :=
  sInf {k : ℕ | ∃ c : G.edgeSet → Fin k, G.IsStrongEdgeColoring c}
```

In [`FormalConjectures/ErdosProblems/149.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/149.lean), the open conjecture `erdos_149` and the solved cubic case `erdos_149.variants.max_degree_le_three` are stated with the exact quantification:

```lean
theorem erdos_149 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.strongChromaticIndex : ℝ) ≤ 5 / 4 * (G.maxDegree : ℝ) ^ 2

theorem erdos_149.variants.max_degree_le_three (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.maxDegree ≤ 3) :
    G.strongChromaticIndex ≤ 10
```

Our main theorem `Erdos149.degree_six` (declared in `Solution.lean`, proved from `degree_six_thm` in `Erdos149/Six.lean`; the same statement is left as a `sorry` in the Mathlib-only `Challenge.lean`, which is what a registry compares `Solution.lean` against) uses the exact same signature and pinned `SimpleGraph.strongChromaticIndex` definition:

```lean
theorem degree_six (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 6) : G.strongChromaticIndex ≤ 56
```

### Scope honesty

- **Proved here:** $\chi'_s(G) \le 56$ for every finite simple graph $G$ with $\Delta(G) \le 6$, unconditionally and with no auxiliary hypotheses.
- **Not proved here:** The Erdős–Nešetřil conjectured tight bound $\chi'_s(G) \le 45$ at $\Delta = 6$ (a gap of $11$ colors above the $C_5[3]$ lower bound $45$ remains open), the full Erdős–Nešetřil conjecture `erdos_149` for arbitrary $\Delta$, or bounds for $\Delta \ge 7$.

## Mathematical proof

The proof is completely elementary and conceptual (no large case tables or computer-assisted certificates). For a finite simple graph $G$ with $\Delta(G) \le d$ (here $d = 6$, $k = 56$), it decomposes the problem into four clean stages:

### 1. Component-wise reduction to $6$-regular components (`Greedy.lean`, `Stars.lean`, `Order.lean`, `Finish.lean`, `Components.lean`)

- For any edge $e = xy$, every edge conflicting with $e$ in $L(G)^2$ is incident with a vertex in the center set $(N(x) \setminus \{y\}) \cup (N(y) \setminus \{x\})$ (`Stars.cover`), which has size at most $2d - 2$ (`Stars.size_centers`).
- Whenever an edge is peeled with at least one star missing at a conflict center (`Stars.missing_star`), its number of already-colored conflicts is bounded by $(2d - 3)d$ (`Order.order_extend`). At $d = 6$, $(2 \cdot 6 - 3) \cdot 6 = 54 < 56$.
- Consequently, any connected component containing a vertex of degree strictly less than $6$ can be ordered by breadth-first layers from that vertex and strongly $56$-edge-colored greedily (`Order.irregular`, `Order.six_irregular_thm`). Since distinct connected components do not interact, `Components.regular_reduction_thm` (the public `Erdos149.regular_reduction` of `Solution.lean`) reduces `degree_six_thm` to strongly $56$-edge-coloring every **$6$-regular** connected component $C$.

### 2. Triangle-free $6$-regular components (`Deficit.lean`, `Root.lean`, `Transversal.lean`, `Paint.lean`, `Girth.lean`, `Two.lean`, `Exchange.lean`, `Groups.lean`, `Square.lean`)

Fix a $6$-regular triangle-free connected component $C$. Choosing a root vertex $v \in C$, we precolor a small matching $P$ among the distance-$2$ branch edges $\{wx : w \in N(v),\; x \in N(w) \setminus \{v\}\}$ using only $1$ or $2$ colors, peel the remaining edges outside $v$ in BFS order back toward $v$ (each having $\le (2d - 3)d + 1 = 55 < 56$ conflicts when at most one precolored edge touches each star), and finally color the $6$ spokes incident with $v$ (`Root.regular_root`, `Finish.colour_last`, `Deficit.root_deficit`).

- **Girth $\ge 5$ (no $C_3$ and no $C_4$, `Transversal.lean`, `Paint.lean`, `Girth.lean`):** The six branches $W(w) = N(w) \setminus \{v\}$ ($|W(w)| = 5$) are pairwise disjoint and *sparse* (each $x \in W(i)$ has at most one neighbor in any other $W(j)$). The transversal lemma (`Transversal.transversal`) selects an independent transversal $f(w) \in W(w)$ for all $6$ neighbors $w \in N(v)$, giving a strongly independent matching $P$ of $6$ edges colored with **$1$ color** (`Paint.paint`), saving $5$ colors on the final $6$ spokes (`Girth.girth_component_thm`, `Girth.six_girth_thm`).
- **Triangle-free with a $4$-cycle (`Two.lean`, `Exchange.lean`, `Groups.lean`, `Square.lean`):** Pick a root $v \in C$ lying on a $4$-cycle and measure the Hall-type demand $r$ of the shared-neighbor deficits (`Groups.demand`, `Square.square_demand`).
  - If $r \le 1$, the shared-neighbor deficits already absorb the spoke conflicts with $P = \emptyset$ (`Square.six_no_triangle_thm`).
  - If $2 \le r < 6$, `Groups.groups` finds $I \subseteq N(v)$ with $|I| = r + 1$ and private branch subsets $W(i) \subseteq N(i) \setminus \{v\}$ of size $\ge r - 1$. Selecting $f(i) \in W(i)$ to minimize the number of induced edges among $\{f(i) : i \in I\}$ (`Exchange.optimum`, `Exchange.few_edges`) forces either $|I| \le 4$ or fewer than $10$ induced edges; in either case the triangle-free graph on $I$ is $2$-colorable (`Two.two`). Precoloring the resulting $r + 1$ edges of $P$ with at most $2$ colors (`Square.square_paint`) gives the exact color saving needed by `Root.regular_root` (`Square.six_no_triangle_thm`, `Square.six_triangle_free_thm`).

### 3. Triangle-containing $6$-regular components (`Fan.lean`, `Reserve.lean`, `Selective.lean`, `Triangle.lean`)

Suppose $C$ is a $6$-regular component containing a triangle $T = \{a, b, c\}$ (`Triangle.fan_exists_thm` yields `Fan C 6 T`). Partition the edges of $C$ into three disjoint sets:
1. `remote C T`: edges disjoint from $T$;
2. `wings G T`: the at most $3(d - 2) = 12$ edges joining vertices of $T$ to their outside neighbors $N(a) \setminus T$;
3. the $3$ edges inside the triangle $T$.

- Each of the $3$ triangle edges $ab \subseteq T$ has endpoints sharing the third vertex $c \in T$, so its conflict center set has size at most $2d - 3 = 9$, giving at most $9 \cdot 6 = 54 < 56$ conflicts in all of $C$. Hence any strong $56$-coloring of `remote C T ∪ wings G T` extends greedily over the $3$ triangle edges (`Triangle.add_light`, `Triangle.triangle_component_thm`).
- For every wing $ax \in \mathrm{wings}(G, T)$, `Fan.fan_bound` shows that the number of remote edges conflicting with $ax$ is at most $\mathrm{limit}(6) = (6 - 3)(6 - 1) + (6 - 1)\cdot 6 = 45$ (note $45 + 12 = 57$, just $1$ above the palette $56$).
- Call $a \in T$ *tight* (`Selective.tightAt`) if every wing $ax$ at $a$ has at least $44$ remote conflicts.
  - If no vertex $a \in T$ is tight, each of the $3$ vertices of $T$ has a wing with at most $43$ remote conflicts; after greedily coloring `remote C T` toward $T$ (`Order.order_extend`), those wings have at least $56 - 43 = 13 > 12$ available colors, allowing all wings to be colored (`Selective.triangle_lists`, `Triangle.spoke_complete_thm`).
  - If some $a \in T$ is tight, `Fan.fan_bound` forces abundant *fresh* vertices at distance $2$ from $a$, from which `Reserve.reserve` and `Selective.select_at` extract a monochromatic strongly independent pair $P \subseteq \mathrm{remote}(C, T)$ of $d - 4 = 2$ edges that both conflict with all $4$ wings at $a$. Coloring `P` with a single color saves $1$ color on every wing at $a$, extending through `remote C T` and `wings G T` (`Selective.triangle_lists`, `Triangle.spoke_complete_thm`) and finally over $T$ (`Triangle.triangle_component_thm`).

### 4. Top-level assembly (`Six.lean`)

`degree_six_thm` applies `regular_reduction_thm` and splits each $6$-regular component $C$ on whether `NoTri C` holds, closing the triangle-free case by `six_no_triangle_thm` and the triangle case by `fan_exists_thm` + `triangle_component_thm`. `Solution.lean` declares the public theorem `Erdos149.degree_six` from it, and the nine other public headline theorems `Erdos149.regular_reduction`, `six_irregular`, `six_girth`, `girth_component`, `six_no_triangle`, `six_triangle_free`, `fan_exists`, `spoke_complete` and `triangle_component` from their `*_thm` backing theorems in the same way, with the statements of `Challenge.lean` word for word.

## Repository layout & module inventory

All 20 proof modules under `Erdos149/` (1,987 lines total) are built by `lake build Erdos149.Six`, together with `Challenge.lean` and `Solution.lean`, and kernel-replayed by `leanchecker`. Every Lean file starts with `module`, every import is a `public import`, and every file exports its declarations with `@[expose] public section`. The ten public headline theorems keep their `Erdos149.*` names and are declared in `Solution.lean`; their proofs are the `*_thm` backing theorems of the proof modules, and `Challenge.lean` (Mathlib only) repeats their statements with `sorry` together with the definitions they mention.

| Module | Lines | Role |
|---|---:|---|
| `Erdos149/Pinned.lean` | 57 | Byte-for-byte pinned `StronglyIndependent`, `IsStrongEdgeColoring`, `strongChromaticIndex` |
| `Erdos149/Greedy.lean` | 88 | Partial valid colorings (`Good`), conflict sets (`blocked`), greedy extension and peeling |
| `Erdos149/Stars.lean` | 92 | Conflict-center star covers and missing-star degree bounds |
| `Erdos149/Order.lean` | 105 | BFS peeling from a seed set; `irregular`, `six_irregular_thm` |
| `Erdos149/Finish.lean` | 90 | List-coloring completion (`colour_last`), color-saving lemma (`saved`), `root_finish` |
| `Erdos149/Components.lean` | 102 | Connected-component decomposition and `regular_reduction_thm` |
| `Erdos149/Deficit.lean` | 92 | Branch sizes and shared-neighbor conflict deficits (`root_deficit`) |
| `Erdos149/Root.lean` | 83 | Rooted coloring extension for regular components (`regular_root`) |
| `Erdos149/Transversal.lean` | 165 | Sparse-family independent transversal (`transversal`, `finish_picks`) |
| `Erdos149/Paint.lean` | 101 | Precoloring branch matchings without internal conflicts (`paint_core`, `paint`) |
| `Erdos149/Girth.lean` | 71 | Regular girth $\ge 5$ components (`girth_component_thm`, `six_girth_thm`) |
| `Erdos149/Two.lean` | 100 | $2$-colorability of triangle-free graphs with $|I| \le 4$ or $< 10$ edges (`two`) |
| `Erdos149/Exchange.lean` | 121 | Local-exchange minimization of induced edges across branches (`few_edges`) |
| `Erdos149/Groups.lean` | 90 | Hall-like demand extraction and private branch subsets (`demand`, `groups`) |
| `Erdos149/Square.lean` | 113 | Triangle-free $6$-regular case with $4$-cycles (`six_no_triangle_thm`, `six_triangle_free_thm`) |
| `Erdos149/Fan.lean` | 144 | Triangle fan structure, `remote`/`wings`, and remote conflict bound (`fan_bound`) |
| `Erdos149/Reserve.lean` | 91 | Extraction of fresh non-adjacent targets for tight triangle vertices (`reserve`) |
| `Erdos149/Selective.lean` | 133 | Monochromatic pair precoloring and wing list-size guarantees (`select_at`, `triangle_lists`) |
| `Erdos149/Triangle.lean` | 121 | Triangle-component completion (`fan_exists_thm`, `spoke_complete_thm`, `triangle_component_thm`) |
| `Erdos149/Six.lean` | 28 | Main theorem `degree_six_thm` |
| `Challenge.lean` | 290 | The ten headline statements with `sorry`, over Mathlib only: the three pinned `SimpleGraph` definitions and `Good`, `localEdges`, `RegularSet`, `NoTri`, `NoSquare`, `Fan`, `outside`, `remote`, `wings`, `PairDK` copied word for word |
| `Solution.lean` | 135 | The public theorems `Erdos149.degree_six`, `regular_reduction`, `six_irregular`, `six_girth`, `girth_component`, `six_no_triangle`, `six_triangle_free`, `fan_exists`, `spoke_complete`, `triangle_component`, proved from the backing theorems |

Additional verification and metadata files:
- `upstream/StrongEdgeColouring.lean.txt` & `upstream/149.lean.txt` — verbatim reference copies from `google-deepmind/formal-conjectures` commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (not imported as Lean dependencies).
- `scripts/check_upstream.py` — checks SHA-256 digests of the upstream copies and byte-for-byte identity of the `SimpleGraph` definitions in `Erdos149/Pinned.lean`.
- `scripts/lean_gate.py`, `scripts/leanlex.py`, `scripts/lean/GateAudit.lean` — source scan, `lake build`, manifest pin check, `leanchecker` kernel replay of all 21 local modules, and out-of-band transitive axiom audit.
- `scripts/lean/CheckStatement.lean` — kernel-checked declarations that `Erdos149.degree_six` is a theorem whose type is definitionally equal to `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56`, plus `#print axioms` for it.
- `comparator.json` — the Comparator configuration: modules `Challenge`/`Solution`, the ten theorem names, the three standard axioms.
- `formalization.yaml` — registry metadata (formalization.yaml v0.4).
- `verify.sh` & `.github/workflows/verify.yml` — one-command local and CI verification.
- `.github/workflows/palomar-preflight.yml` — Palomar's reusable mechanical-preflight workflow, pinned to `PalomarRegistry/PalomarSubmission@c18d9ea8e9c24a9e334bc0e6c0900b241162ea92`.

## Verification

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3:

```bash
bash verify.sh
```

`verify.sh` runs:
1. `python3 -I -B scripts/check_upstream.py` — verifies pinned upstream SHA-256 digests and byte-for-byte match of `Erdos149/Pinned.lean`.
2. A Python check that `Challenge.lean` copies the three `SimpleGraph` definitions of `Erdos149/Pinned.lean` and the ten project definitions word for word, and that the ten statements are identical in `Challenge.lean`, `Solution.lean` and the backing `*_thm` theorems of the project files.
3. `lake exe cache get` (only when `.lake/packages/mathlib/.lake/build` is absent), then `lake env lean Challenge.lean` — must elaborate with exactly ten `declaration uses 'sorry'` warnings and no other diagnostic.
4. `python3 scripts/lean_gate.py` on `Erdos149.Six` and `Solution` with the ten backing theorems and the ten public theorems (`Erdos149.degree_six`, `Erdos149.regular_reduction`, `Erdos149.six_irregular`, `Erdos149.six_girth`, `Erdos149.girth_component`, `Erdos149.six_no_triangle`, `Erdos149.six_triangle_free`, `Erdos149.fan_exists`, `Erdos149.spoke_complete`, `Erdos149.triangle_component`), performing source scan, `lake build`, manifest pin check, `leanchecker` kernel replay across all 21 local modules, and out-of-band axiom audit confirming ONLY `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, zero `admit`, zero `native_decide` in `Solution.lean` and everything it imports).
5. `lake env lean scripts/lean/CheckStatement.lean` — confirms in the Lean kernel (by declarations the kernel has to accept) that `Erdos149.degree_six` is a theorem whose type is definitionally equal to `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56`, and that its axioms are among `propext`, `Classical.choice` and `Quot.sound`.

GitHub Actions executes `bash verify.sh` on every push to `main`, tag `v*`, and pull request (`.github/workflows/verify.yml`). A push to `main` also runs Palomar's mechanical preflight (`.github/workflows/palomar-preflight.yml`), which is advisory and is not a registry submission.

## Prior work

Checked on **20 December 2026** across `teorth/erdosproblems`, `erdosproblemaday.com/problem/149`, `google-deepmind/formal-conjectures`, the Palomar Registry (`data.palomar-registry.org`), arXiv, Hexagon, Zenodo, GitHub, and web search. Prior works are cited neutrally without judging correctness:

- **Conjecture & classical baselines:** P. Erdős and J. Nešetřil (1985; Erdős 1988) and R. J. Faudree, A. Gyárfás, R. H. Schelp, and Zs. Tuza (1989/1990) conjectured $\chi'_s(G) \le \frac{5}{4}\Delta^2$ for even $\Delta$ ($45$ at $\Delta = 6$, attained by the $3$-blow-up of $C_5$) and $\frac{1}{4}(5\Delta^2 - 2\Delta + 1)$ for odd $\Delta$. At $\Delta = 6$, greedy coloring of $L(G)^2$ gives $\chi'_s(G) \le 2\Delta^2 - 2\Delta + 1 = 61$, and Brooks's theorem reduces this to $60$.
- **Unrestricted $\Delta \le 6$ bound $57$ (Runze Wang, September 2026):** R. Wang, *Strong edge coloring of graphs with maximum degree $6$* ([`arXiv:2609.33945`](https://arxiv.org/abs/2609.33945), 27 September 2026), proves $\chi'_s(G) \le 57$ for every graph $G$ with $\Delta(G) \le 6$, improving the previous unrestricted bound of $60$. Our Lean 4 theorem `Erdos149.degree_six` gives an independent, machine-checked proof of $\chi'_s(G) \le 56$, strictly improving the arXiv bound of $57$.
- **Unrestricted explicit finite-degree preprint claiming $55$ at $\Delta = 6$ (Tomás Correia, 19 December 2026):** T. Correia, *Explicit Finite-Degree Bounds for the Strong Chromatic Index of General and Bipartite Graphs* ([`zenodo:25408224`](https://zenodo.org/records/25408224), DOI `10.5281/zenodo.25408224`, 19 December 2026; companion repo `Toolbloxindex/solved-problems`), presents a prose preprint and Python verification suite (with proof-assistant formalization explicitly listed as pending) claiming $\chi'_s(G) \le \min(2d^2 - 3d + \mathbf{1}_{d \le 16}, \lfloor 191 d^2 / 100 \rfloor)$ for all $d \ge 5$, specifically $36$ at $d = 5$, $55$ at $d = 6$, and $78$ at $d = 7$. Our repository was developed independently and provides a complete, self-contained, Lean 4 kernel-verified formalization of $\chi'_s(G) \le 56$ for all $\Delta(G) \le 6$ on standard axioms only.
- **Sparse $\Delta \le 6$ graphs (Xiaolei Lu & Yong-De Feng, November 2026):** X. Lu and Y.-D. Feng, *On strong edge-coloring of graphs with maximum degree 6* ([`arXiv:2612.00031`](https://arxiv.org/abs/2612.00031), 24 November 2026), prove $\chi'_s(G) \le 45$ for graphs with $\Delta(G) \le 6$ under the additional sparsity assumption $\mathrm{mad}(G) < 26/5$.
- **Asymptotic and large-$\Delta$ bounds:** Classical asymptotic improvements by M. Molloy and B. Reed (1997), H. Bruhn and F. Joos (2018), M. Bonamy, T. Perrett, and L. Postle (2022), and E. Hurley, R. de Joannis de Verclos, and R. J. Kang (2022, $1.772\Delta^2$) were recently followed by E. Davey, E. Hurley, R. de Joannis de Verclos, R. J. Kang, and J. Volec (`arXiv:2607.12461`, $1.73\Delta^2$), R. Wang (`arXiv:2611.22031`, $1.6388\Delta^2$), `arXiv:2612.02357` ($1.3332\Delta^2$ for sufficiently large $\Delta$), R. I. Garcia, B. Lidický, and A. Methuku (`hexagon:2612.03776v1`, December 2026; `methuku-git-hub/erdos-nesetril-lean`, large $\Delta$), and Q. Peng and P. Wu (`zenodo:25033813` / `zxcipo753/erdos-nesetril-strong-chromatic-index-record`, December 2026, exact bound for $\Delta \ge 10^{1000}$ and explicit all-$\Delta$ error terms capped at $2\Delta^2$). None of these yields $\chi'_s(G) \le 56$ for unrestricted $\Delta \le 6$.
- **Small-$\Delta$ ($\Delta \le 4$) and strong-clique developments:** For $\Delta \le 3$, L. D. Andersen (1992) and P. Horák, Q. He, and W. T. Trotter (1993) proved $\chi'_s(G) \le 10$. For $\Delta \le 4$, D. W. Cranston (2006) proved $\le 22$ and M. Huang, M. Santana, and G. Yu (2018) proved $\le 21$. For strong cliques $\omega(L(G)^2)$, H. Kumar, B. Mohar, and S. Pragada ([`arXiv:2607.02698`](https://arxiv.org/abs/2607.02698), July 2026; highlighted in [`erdosproblemaday.com/day/149-degree4-strong-clique-20`](https://erdosproblemaday.com/day/149-degree4-strong-clique-20), August 2026) proved $\omega(L(G)^2) \le \frac{2607}{1987}\Delta^2$, giving $\omega(L(G)^2) \le 20$ at $\Delta = 4$; `arXiv:2611.38638` (November 2026) addresses the Faudree–Gyárfás–Schelp–Tuza strong-clique conjecture for multigraphs. Recent December 2026 $\Delta = 4$ works include G. Kumar ([`zenodo:25085052`](https://zenodo.org/records/25085052) / `hapybeing/erdos-nesetril-delta4-theorems`, fractional stability and structural reductions), `James-Software/erdos-149` (Lean 4 cut-gluing and $\Delta \le 4$ reductions), and P. Wu and Q. Peng (`zenodo:25164230` / `zxcipo753/erdos-nesetril-conjecture-maximum-degree-four`, $\chi'_s(G) \le 20$ at $\Delta \le 4$).
- **Other formalizations & registries:** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/149.lean) (PR #6665, merged 14 December 2026) provides the pinned Lean 4 definitions and problem statement. No matching $\Delta \le 6$ formalizations appeared in the Palomar Registry search API on 20 December 2026.

## AI assistance & review

Proof discovery and Lean 4 formalization were developed with Codex, followed by independent blind mathematical review (no objection found), independent blind Lean statement fidelity audit (pass, zero critical or major issues), upstream byte-for-byte definition check (`scripts/check_upstream.py`), `leanchecker` kernel replay across all 20 proof modules, out-of-band axiom audit across the 10 headline declarations (`scripts/lean_gate.py`), and explicit kernel definitional-equality statement verification (`scripts/lean/CheckStatement.lean`). The version 0.2.0 port to Lean v4.37.0 and the module system, the `Challenge.lean`/`Solution.lean` pair and the registry metadata were made by a GLM 5.4 session; they were checked by the same mechanical gate and by the textual identity check in `verify.sh`, and no separate agent statement check was made of them. Reviewed and authorized for publication by Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr)).

## Citation

See [`CITATION.cff`](CITATION.cff).

## Changes in 0.2.0

- Ported the project from Lean and Mathlib `v4.34.1` to `v4.37.0` (Palomar's supported toolchain floor is `v4.35.0-rc2`) and to Lean's module system: every Lean file starts with `module`, every import is public, and every file exports its declarations with `@[expose] public section`; `scripts/lean/GateAudit.lean` and `scripts/lean/DeclsDump.lean` make `main` public for `lean --run`. Two core renames of v4.37.0 were applied (`if_pos`/`if_neg` became `ite_eq_left`/`ite_eq_right` in `Transversal.lean` and `Exchange.lean`). The linters that are new in v4.37.0 reported thirteen items, all fixed without touching a proof body: nine theorems and lemmas (`to_index`, `colour_last`, `saved`, `regular_closed`, `hits_card`, `mass_mono`, `mass_erase`, `two`, `add_light`) now `omit` instance variables that their statements do not use (their statements lose only unused `[Fintype V]`, `[DecidableEq V]` or `[DecidableRel G.Adj]` binders and are otherwise the same), and four unused hypotheses keep their positions under `_`-prefixed names (`_h` in `saved`, `_sub` in `few_edges`, `_ha` and `_hx` in `private_fresh`). The statements of the ten headline theorems and all proof bodies are otherwise unchanged; a normalized diff of every Mathlib name the proofs use between the two Mathlib checkouts showed no change of statement. `scripts/lean/CheckStatement.lean` now makes its kernel check with declarations that the kernel has to accept, instead of a `#eval` that read the environment: under the module system of v4.37.0, the environment of a running `#eval` presents imported theorems without their proofs, so the old lookup could not see `Erdos149.degree_six` as a theorem. The build now has no warnings other than the ten `sorry` of `Challenge.lean`.
- Added `Challenge.lean` (Mathlib-only: the three pinned `SimpleGraph` definitions, the ten project definitions the statements reach, and the ten headline statements with `sorry`), `Solution.lean` (proves them from the project files), `comparator.json`, a root `formalization.yaml` (replacing the `palomar/` draft) and the Palomar preflight workflow.
- The ten headline theorems keep their public names `Erdos149.degree_six`, `Erdos149.regular_reduction`, `Erdos149.six_irregular`, `Erdos149.six_girth`, `Erdos149.girth_component`, `Erdos149.six_no_triangle`, `Erdos149.six_triangle_free`, `Erdos149.fan_exists`, `Erdos149.spoke_complete` and `Erdos149.triangle_component`, now declared in `Solution.lean`; their proofs are `degree_six_thm` (`Erdos149/Six.lean`), `regular_reduction_thm` (`Components.lean`), `six_irregular_thm` (`Order.lean`), `girth_component_thm` and `six_girth_thm` (`Girth.lean`), `six_no_triangle_thm` and `six_triangle_free_thm` (`Square.lean`), `fan_exists_thm`, `spoke_complete_thm` and `triangle_component_thm` (`Triangle.lean`), with the same statements as before.
- `verify.sh` additionally checks the definition and statement identity between `Challenge.lean`, `Solution.lean` and the project files, elaborates `Challenge.lean` (exactly ten `sorry` warnings), and runs the gate on `Solution` as well (20 audited declarations).
- `lakefile.toml`: `defaultTargets` name the module `Erdos149.Six` together with `Challenge` and `Solution`, so that a plain `lake build` does not look for a root module `Erdos149.lean`.
- Corrected the author metadata to Nicolas Fernando Martini (the 0.1.x files carried a wrong name).

The mathematics and the informal account above are unchanged.

## License

Copyright 2026 Nicolas Fernando Martini. Original code, verification scripts, and Lean 4 proofs are licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
