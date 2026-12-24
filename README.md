# Strong Chromatic Index at Most 56 (Δ ≤ 6) and 79 (Δ ≤ 7) (Erdős Problem #149)

**Version 0.3.0 (24 December 2026).** This version adds a second headline theorem: every finite simple graph with maximum degree at most $7$ has strong chromatic index at most $79$ (`Erdos149.degree_seven`). It is one new module (`Erdos149/Seven.lean`); the twenty modules of 0.2.0 are unchanged. The published unrestricted bound at $\Delta = 7$ is $2\Delta(\Delta - 1) = 84$ (greedy colouring of the square of the line graph gives $85$; Brooks' theorem gives $84$; it is also the bound listed for $\Delta \ge 7$ in [Correia's preprint](https://zenodo.org/records/25408224), which claims $78$ in prose with proof-assistant formalization pending). So $79$ is the strongest *kernel-verified* bound at $\Delta = 7$, not the strongest claimed one. The conjectured value $58$ at $\Delta = 7$ remains open.

**Version 0.2.0.** The [Erdős–Nešetřil conjecture](https://www.erdosproblems.com/149) ([Erdős Problem #149](https://www.erdosproblems.com/149), `Erdos149.erdos_149` in `FormalConjectures/ErdosProblems/149.lean`) predicts $\chi'_s(G) \le \frac{5}{4}\Delta(G)^2$ for even maximum degree $\Delta$ (hence $\chi'_s(G) \le 45$ at $\Delta = 6$, attained by the $3$-blow-up of $C_5$). Both the conjectured bound $45$ at $\Delta = 6$ and the general Erdős–Nešetřil conjecture remain **open**.

**Documentation change of 21 December 2026.** After the tracker review, the section *Mathematical proof* was rewritten as a plain four-stage outline taken from the Lean files (the reviewer had not been able to follow the earlier description), one arXiv identifier in *Prior work* was corrected, one recent large-$\Delta$ paper was added, and the record of the 21 December recheck was added. No Lean file, script, theorem or statement changed.

This repository provides an independent, self-contained, **Lean 4 kernel-verified proof** (21 proof modules, 2,596 lines of pure combinatorics, plus `Challenge.lean` and `Solution.lean`; the 13 headline theorems and their backing theorems audited; standard axioms only, zero `sorry`/`admit`/`native_decide` outside the thirteen statement holes of `Challenge.lean`) of the unrestricted upper bound $56$ for maximum degree at most $6$ and of $79$ for maximum degree at most $7$ (version 0.3.0):

```lean
theorem Erdos149.degree_six :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56
```

The second headline theorem (0.3.0) has the same shape at degree $7$:

```lean
theorem Erdos149.degree_seven :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 7 → G.strongChromaticIndex ≤ 79
```

Every finite simple undirected graph $G$ with $\Delta(G) \le 6$—with **zero extra hypotheses** (no connectivity, regularity, girth, density, bipartiteness, or triangle-freeness assumptions)—admits a strong edge coloring using at most **$56$** colors. This strictly improves Runze Wang's September 2026 arXiv bound of **$57$** ([`arXiv:2609.33945`](https://arxiv.org/abs/2609.33945), which had improved $60$) and is machine-checked in Lean 4 on standard axioms only; independently, Tomás Correia's 19 December 2026 Zenodo preprint ([`zenodo:25408224`](https://zenodo.org/records/25408224), prose + Python verification suite, proof-assistant formalization pending) claims $\chi'_s(G) \le 55$ for $\Delta(G) \le 6$ (and more generally $\min(2d^2 - 3d + \mathbf{1}_{d \le 16}, \lfloor 1.91 d^2 \rfloor)$ for $d \ge 5$).

**Author:** Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr))  
**Upstream definitions:** `SimpleGraph.StronglyIndependent`, `SimpleGraph.IsStrongEdgeColoring`, and `SimpleGraph.strongChromaticIndex` in `Erdos149/Pinned.lean` match [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean) **byte-for-byte** at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (`StrongEdgeColouring.lean` SHA-256 `21028cce0983a746ef2d3ed0ef38f9c09244a551490cb5202448ec0e51f3614b`; `149.lean` SHA-256 `6f8393354fd7b2afb38b11f7e83ace1555038abb584cce67c21399407722249b`).  
**Prior work note (checked 20 December 2026; rechecked on 21 and 24 December 2026):** For unrestricted graphs with $\Delta(G) \le 6$, the trivial greedy bound is $2\Delta^2 - 2\Delta + 1 = 61$, Brooks's theorem gives $60$, Runze Wang (`arXiv:2609.33945`, September 2026) proves $\chi'_s(G) \le 57$, and Tomás Correia ([`zenodo:25408224`](https://zenodo.org/records/25408224), 19 December 2026, prose preprint with Python verification suite and proof-assistant formalization listed as pending) claims $\chi'_s(G) \le 55$ at $\Delta = 6$ (as part of a general bound $\min(2d^2 - 3d + \mathbf{1}_{d \le 16}, \lfloor 191 d^2 / 100 \rfloor)$ for $d \ge 5$). Xiaolei Lu and Yong-De Feng (`arXiv:2612.00031`, November 2026) prove $\chi'_s(G) \le 45$ under the sparse-graph condition $\mathrm{mad}(G) < 26/5$, while recent asymptotic / large-$\Delta$ and $\Delta \le 4$ results address other degree regimes (see **Prior work** below).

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
- **Proved here (0.3.0):** $\chi'_s(G) \le 79$ for every finite simple graph $G$ with $\Delta(G) \le 7$, unconditionally and with no auxiliary hypotheses.
- **Not proved here:** the conjectured $58$ at $\Delta = 7$ and any bound for $\Delta \ge 8$; the Erdős–Nešetřil conjectured tight bound $\chi'_s(G) \le 45$ at $\Delta = 6$ (a gap of $11$ colors above the $C_5[3]$ lower bound $45$ remains open), and the full Erdős–Nešetřil conjecture `erdos_149` for arbitrary $\Delta$.

## Mathematical proof

*(This outline was rewritten on 21 December 2026 from the Lean files, after a reviewer could not follow the earlier description. The earlier text spoke of breadth-first orders of colouring that the proofs do not build, and it misstated one count in the triangle-free case. No Lean file changed.)*

Throughout, $d = 6$ and $k = 56$. Two edges *conflict* if they are not strongly independent. For an edge $e$ and a set $S$ of edges, `blocked G S e` is the set of edges of $S$ other than $e$ that conflict with $e$. A colouring of a set $S$ of edges is `Good` if conflicting edges of $S$ have different colours.

**Three elementary tools (`Greedy.lean`, `Stars.lean`).**

- *Greedy step (`Greedy.extend`).* An uncoloured edge $e$ can be added to a good colouring of $S$ whenever the edges of `blocked G S e` use fewer than $k$ colours.
- *Peeling (`Greedy.peel`).* If every nonempty set of edges still to colour has an edge with at most 55 conflicts inside that set, then all edges can be coloured with 56 colours: peel off such an edge, colour the rest by induction, and colour the peeled edge last. No explicit order is constructed; the order is the induction.
- *Where the conflicts are (`Stars.cover`, `Stars.conflict_bound`, `Stars.missing_star`).* Every edge conflicting with $xy$ has an endpoint in the *centre set* $(N(x) \setminus \{y\}) \cup (N(y) \setminus \{x\})$. With maximum degree at most $d$, the edge $xy$ conflicts with at most $((\deg x - 1) + (\deg y - 1))\,d \le (2d-2)d$ edges. If one centre $u$ is known to carry at most $m$ of the edges in question, the bound improves to $(2d-3)d + m$. At $d = 6$ these read $60$ and $54 + m$.

### Stage 1. Reduce to the 6-regular components (`Components.lean`, `Order.lean`)

- *Components do not interact* (`Components.all_components`), so each can be coloured on its own.
- *Peeling with precoloured edges (`Order.order_extend`).* Let $E$ be the edges to colour and $P \subseteq E$ a set of precoloured edges such that every vertex lies on at most $m$ of them, with $(2d-3)d + m < k$. Assume also that every $d$-regular set of vertices that is closed under adjacency contains a vertex all of whose edges in $E$ lie in $P$. Then the colouring of $P$ extends to $E$. The proof is strong induction on $E$; unless everything is already coloured, some uncoloured edge has fewer than $k$ conflicts. Otherwise let $T$ be the set of vertices on uncoloured edges. A vertex $x \in T$ must have degree exactly $d$: with one neighbour missing, the first bound of the tools gives at most $(2d-3)d$ conflicts. And all its neighbours must lie in $T$: a neighbour $u \notin T$ has all its edges of $E$ in $P$, at most $m$ of them, and is a centre, so the second bound gives at most $(2d-3)d + m$ conflicts. So $T$ is a $d$-regular closed set containing a vertex with an uncoloured edge, contrary to the assumption.
- *Components that are not 6-regular (`Components.regular_reduction_thm`, which runs `order_extend` with the idea of `Order.irregular` and `Order.six_irregular_thm`).* Take $P = \emptyset$ and $m = 0$. The assumption on $d$-regular sets holds because such a set is a union of whole components, so none of its vertices can lie in a component that has a vertex of degree below $6$. Since $(2 \cdot 6 - 3) \cdot 6 = 54 < 56$, every component that is not 6-regular is 56-edge-colourable. It remains to colour each 6-regular connected component.

### Stage 2. Triangle-free 6-regular components (`Root.lean`, `Deficit.lean`, `Finish.lean`; then `Girth.lean`, or `Square.lean` with `Transversal.lean`, `Paint.lean`, `Two.lean`, `Exchange.lean`, `Groups.lean`)

**The rooted scheme (`Root.regular_root`).** Let $C$ be a $d$-regular component and let $v \in C$ be a root. The $d$ edges at $v$ are the *spokes*; they are coloured last. For a neighbour $w$ of $v$, let $\mathrm{shared}(v,w)$ be the set of neighbours of $w$, other than $v$, that are adjacent to some other neighbour of $v$; they close a 4-cycle through $v$. The scheme needs a set $P$ of precoloured edges, each joining a neighbour $w$ of $v$ to a vertex of $N(w) \setminus \{v\}$, such that $P$ is a matching with a good colouring (edges of one colour are strongly independent), and it needs a *savings* condition: every nonempty set $J$ of neighbours of $v$ contains a member $w$ with
$$|J| + |\mathrm{col}(P)| \le 1 + |P| + |\mathrm{shared}(v,w)|,$$
where $\mathrm{col}(P)$ is the set of colours used on $P$. Given these, and $(2d-3)d + 1 < k$ and $(d-1)^2 + (d-1)d + 1 \le k$ (at $d = 6$: $55 < 56$ and $56 \le 56$), the component is $k$-edge-colourable. The proof has two steps.

- *Colour everything except the spokes* by `order_extend` with $m = 1$: a vertex lies on at most one edge of the matching $P$.
- *Colour the spokes one at a time* (`Finish.colour_last`, `Finish.saved`, `Deficit.root_deficit`). If $S$ is the set of spokes not yet coloured, it is enough to find $vw \in S$ with $|\mathrm{col}(\mathrm{blocked}(vw))| + |S| \le k$. The edges conflicting with $vw$ lie at the neighbours of $v$ other than $w$ (at most $(d-1)^2 = 25$, as each of them lacks its spoke) and at the neighbours of $w$ other than $v$ (at most $(d-1)d = 30$, one less for each shared vertex, whose edge towards a neighbour of $v$ was counted already). So $|\mathrm{blocked}(vw)| + |\mathrm{shared}(v,w)| \le (d-1)^2 + (d-1)d = 55$. Every edge of $P$ conflicts with every spoke, so $P$ is among the blocked edges and $|\mathrm{col}(\mathrm{blocked})| \le |\mathrm{blocked}| - |P| + |\mathrm{col}(P)|$. Adding the savings inequality for $w$ gives $|\mathrm{col}(\mathrm{blocked}(vw))| + |S| \le 55 + 1 = k$.

It remains to produce $P$ with the savings condition. The choice depends on the 4-cycles of the component.

**(a) No triangle and no 4-cycle (`Girth.girth_component_thm`).** For $w \in N(v)$ put $W(w) = N(w) \setminus \{v\}$, a set of $5 = |N(v)| - 1$ vertices. Every vertex of $W(w)$ has at most one neighbour in each other $W(w')$, since two would form a 4-cycle. From these two facts and the absence of triangles, `Transversal.transversal` produces a *transversal*: a vertex $f(w) \in W(w)$ for each $w$, pairwise non-adjacent. Moreover $f(w)$ is adjacent to no other neighbour of $v$ (else $v, w, f(w)$ and that neighbour form a 4-cycle). So the six edges $w f(w)$ form a strongly independent matching (`Paint.paint`); take them as $P$, with one colour. The savings condition holds with room to spare: $|J| \le 6 = 1 + |P| - |\mathrm{col}(P)|$.

**(b) Triangle-free, with a 4-cycle (`Square.six_no_triangle_thm`).** Choose $v$ on a 4-cycle. With $q(w) = |\mathrm{shared}(v,w)|$, the lemma `Groups.demand` gives a number $r$ such that every nonempty $J \subseteq N(v)$ contains a member $w$ with $|J| \le r + q(w)$, and either $r \le 1$, or $2 \le r$ and some nonempty $J$ has $r + q(w) \le |J|$ for all its members. `Square.square_demand` adds $r < 6$, possible because $v$ lies on a 4-cycle and so some $q(w) \ge 1$.

- If $r \le 1$, take $P = \emptyset$: $|J| \le r + q(w) \le 1 + q(w)$ is the savings condition.
- If $2 \le r \le 5$, `Groups.groups` gives a set $I \subseteq N(v)$ of $r + 1$ neighbours and, for each $i \in I$, a set $W(i) \subseteq N(i) \setminus \{v\}$ of at least $r - 1$ vertices, none of which is adjacent to another member of $I$. (If the set $J$ above has exactly $r$ members, one adds a further neighbour of $v$ and takes the full branches; otherwise one takes $r + 1$ members of $J$ and deletes the shared vertices.) `Exchange.few_edges` then chooses $f(i) \in W(i)$ with few adjacencies among the chosen vertices: a choice that no single change improves satisfies $(r-1)\,\mathrm{mass} \le (r+1)(d-1)$, where $\mathrm{mass}$ counts each adjacency at both ends. For $r \ge 4$ this gives $\mathrm{mass} < 10$ at $d = 6$, that is at most $4$ edges; for $r \in \{2, 3\}$ there are at most $4$ chosen vertices. In both cases `Two.two` applies: if the chosen vertices span no triangle and there are at most four of them, or the adjacencies among them number fewer than ten counted at both ends, then they are 2-colourable. So the edges $i f(i)$, $i \in I$, form a matching $P$ with $r + 1$ edges and a good colouring with at most $2$ colours (`Square.square_paint`). The savings condition follows: $|J| \le r + q(w) \le 1 + (r+1) - 2 + q(w)$.

### Stage 3. 6-regular components with a triangle (`Triangle.lean`, `Fan.lean`, `Selective.lean`, `Reserve.lean`)

Let $T$ be a triangle of the component (`Triangle.fan_exists_thm`). Its edges fall into three disjoint classes: the *remote* edges, which touch no vertex of $T$; the *wings*, which join a vertex of $T$ to a neighbour outside $T$ (exactly $d - 2 = 4$ for each vertex of $T$, so at most $12$); and the $3$ edges of $T$ itself.

- *The edges of $T$ come last (`Triangle.add_light`).* An edge $ab$ of $T$ conflicts only with edges at $N(a) \setminus \{b\}$ and at $N(b) \setminus \{a\}$, and these two sets share the third vertex of $T$: at most $2d - 3 = 9$ vertices, hence at most $9 \cdot 6 = 54 < 56$ conflicting edges in the whole component. Once everything else is coloured, the three edges of $T$ can be added one by one.
- *Conflicts of a wing (`Fan.fan_bound`).* For a wing $ax$, with $x$ outside $T$, the remote edges conflicting with it lie at the other $d - 3 = 3$ outside neighbours of $a$ (at most $d - 1 = 5$ remote edges each, since the edge to $a$ is not remote) and at the $d - 1 = 5$ neighbours of $x$ other than $a$ (at most $d = 6$ each). Hence there are at most $\mathrm{limit} = (d-3)(d-1) + (d-1)d = 45$. Furthermore, if there are at least $44$, then at least $d - 2 = 4$ of the neighbours of $x$ other than $a$ carry exactly $d$ remote edges that touch no other outside neighbour of $a$, and none of the neighbours of $x$ other than $a$ lies in $T$ or is an outside neighbour of $a$ (`Fan.fresh`, `Reserve.private_fresh`). Call such neighbours *fresh* for $ax$.
- *Colouring the remote edges so that two wings are light (`Selective.triangle_lists`).* Call a wing *light* if the remote edges conflicting with it use at most $k - 3(d-2) = 44$ colours.
  - If no vertex $a \in T$ is *tight* (`Selective.tightAt`: all its wings have at least $44$ remote conflicts), then each vertex of $T$ has a wing with at most $43$. Colour the remote edges with no precoloured edges by `order_extend` (which has room, since $55 < 56$), and take as light wings one such wing at each of two vertices of $T$.
  - If some $a \in T$ is tight, each of its wings $ax$ has at least $4$ fresh neighbours of $x$, and the fresh sets belonging to different wings are disjoint. A greedy choice (`Reserve.reserve`) picks two wings $a x_1$, $a x_2$ and fresh vertices $y_1$, $y_2$ such that the two remote edges $x_1 y_1$ and $x_2 y_2$ form a strongly independent matching $P$ (`Selective.select_at`). Both edges conflict with every wing of $a$, because every wing has the endpoint $a$ and $a$ is adjacent to $x_1$ and to $x_2$. Extend the single colour of $P$ to all remote edges by `order_extend`. For a wing of $a$ the whole of $P$ is among its blocked remote edges, so those use at most $45 + 1 - 2 = 44$ colours: all four wings of $a$ are light. (In general `Selective.select_at` precolours a monochromatic set of $d - 4$ remote edges: a pair at $d = 6$, and a triple at $d = 7$, where a pair would only give $66 + 1 - 2 = 65 > 64$ and the triple gives $66 + 1 - 3 = 64$.)
- *Colouring the wings (`Triangle.spoke_complete_thm`, with `Finish.colour_last`).* The wings are added one at a time. Let $S$ be the wings not yet coloured. If $S$ contains a light wing, that wing has $|\mathrm{col}(\mathrm{blocked})| + |S| \le 44 + 12 = 56$. If it does not, $S$ avoids the two light wings, so $|S| \le 10$, and every wing has at most $45$ remote conflicts: $45 + 10 = 55 \le 56$. So at each step some wing can be coloured.

### Stage 4. Assembly (`Six.lean`)

`degree_six_thm` applies `regular_reduction_thm`. For a 6-regular component $C$: if $C$ is triangle-free, Stage 2 colours it; otherwise Stage 3 does. `Solution.lean` declares the thirteen public theorems from the corresponding `*_thm` theorems.

### Stage 5. Degree 7 (`Seven.lean`, version 0.3.0)

Stages 1 to 3 are written for a general $d$, and at $(d, k) = (7, 79)$ they already colour every component except a triangle-free 7-regular component with a 4-cycle. In Stage 2(b) the demand number $r$ can then be $4$, and the two-colour step needs $(r+1)(d-1) < (r-1)\,10$, which reads $30 < 30$: with $r + 1 = 5$ selected branch vertices the mass can be $10$, the five vertices can form a 5-cycle, and a third colour loses one unit of saving. The new module closes this case by the size of the witness set $J_0$:

- $|J_0| \in \{4, 5, 6\}$: the private parts of the branches have at least $4$ vertices each (the full branches when $|J_0| = 4$), so $4\,\mathrm{mass} \le 30$ and `Two.two` applies.
- $|J_0| = 7$: every neighbour has $q \le 3$. If some selected vertex has at most one neighbour among the others it is still 2-colourable (`two_low`). Otherwise a double count (`rigid`: at least $5 \cdot 3 \cdot 2 = 30$ adjacencies between the selected branch parts and the selected vertices, at most $5 \cdot 6 = 30$) shows that every selected vertex has all of its neighbours but one inside the selected parts. A vertex of the private part of a further neighbour of the root is then adjacent to none of them (`sixth`), which gives a sixth precoloured edge, and the six selections are 3-colourable (`three`: triangle-free, at most five indices, mass at most $10$). Six edges with three colours save as much as five with two: $4 + 3 \le 1 + 6$.

`seven_no_triangle_thm` assembles this with the girth case and `regular_root`; `degree_seven_thm` adds Stage 1 and the triangle case with the pair $(7, 79)$ of `PairDK`.

The files are written for a general $d$ where this costs nothing: `Selective.PairDK` fixes the pairs $(d, k) = (6, 56)$ and $(7, 79)$, and `Order.seven_irregular` is the analogue of Stage 1 for maximum degree $7$. The public theorems cover $d = 6$ (`Erdos149.degree_six`) and $d = 7$ (`Erdos149.degree_seven`, version 0.3.0); no bound is claimed for maximum degree $8$ or more.

## Repository layout & module inventory

All 21 proof modules under `Erdos149/` (2,596 lines) are built by `lake build Erdos149.Seven`, together with `Challenge.lean` and `Solution.lean`, and kernel-replayed by `leanchecker`. Every Lean file starts with `module`, every import is a `public import`, and every file exports its declarations with `@[expose] public section`. The thirteen public headline theorems keep their `Erdos149.*` names and are declared in `Solution.lean`; their proofs are the `*_thm` backing theorems of the proof modules, and `Challenge.lean` (Mathlib only) repeats their statements with `sorry` together with the definitions they mention.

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
| `Erdos149/Selective.lean` | 133 | Precoloring of a monochromatic strongly independent set of $d - 4$ remote edges (a pair at $d = 6$, a triple at $d = 7$) and the wing list sizes it gives (`select_at`, `triangle_lists`) |
| `Erdos149/Triangle.lean` | 121 | Triangle-component completion (`fan_exists_thm`, `spoke_complete_thm`, `triangle_component_thm`) |
| `Erdos149/Six.lean` | 28 | Main theorem `degree_six_thm` |
| `Erdos149/Seven.lean` | 609 | Degree 7: `two_low`, `three`, `rigid`, `sixth`, `mass_bound`, `four_paint`, `seven_no_triangle_thm`, `degree_seven_thm` |
| `Challenge.lean` | 325 | The thirteen headline statements with `sorry`, over Mathlib only: the three pinned `SimpleGraph` definitions and `Good`, `localEdges`, `RegularSet`, `NoTri`, `NoSquare`, `Fan`, `outside`, `remote`, `wings`, `PairDK` copied word for word |
| `Solution.lean` | 171 | The public theorems `Erdos149.degree_six`, `seven_no_triangle`, `seven_triangle_free`, `degree_seven`, `regular_reduction`, `six_irregular`, `six_girth`, `girth_component`, `six_no_triangle`, `six_triangle_free`, `fan_exists`, `spoke_complete`, `triangle_component`, proved from the backing theorems |

Additional verification and metadata files:
- `upstream/StrongEdgeColouring.lean.txt` & `upstream/149.lean.txt` — verbatim reference copies from `google-deepmind/formal-conjectures` commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (not imported as Lean dependencies).
- `scripts/check_upstream.py` — checks SHA-256 digests of the upstream copies and byte-for-byte identity of the `SimpleGraph` definitions in `Erdos149/Pinned.lean`.
- `scripts/lean_gate.py`, `scripts/leanlex.py`, `scripts/lean/GateAudit.lean` — source scan, `lake build`, manifest pin check, `leanchecker` kernel replay of all 22 local modules, and out-of-band transitive axiom audit.
- `scripts/lean/CheckStatement.lean` — kernel-checked declarations that `Erdos149.degree_six` is a theorem whose type is definitionally equal to `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56` and that `Erdos149.degree_seven` is one whose type is definitionally equal to the same statement with `7` and `79`, plus `#print axioms` for both.
- `comparator.json` — the Comparator configuration: modules `Challenge`/`Solution`, the thirteen theorem names, the three standard axioms.
- `formalization.yaml` — registry metadata (formalization.yaml v0.4).
- `verify.sh` & `.github/workflows/verify.yml` — one-command local and CI verification.
- `.github/workflows/palomar-preflight.yml` — Palomar's reusable mechanical-preflight workflow, pinned to `PalomarRegistry/PalomarSubmission@063828e4d5a13cb3a5f7a5f853b3c320e2d980dc` (24 December 2026; re-pinned from `c18d9ea8` in 0.3.0, with the request id `pal149pref02`).

## Verification

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3:

```bash
bash verify.sh
```

`verify.sh` runs:
1. `python3 -I -B scripts/check_upstream.py` — verifies pinned upstream SHA-256 digests and byte-for-byte match of `Erdos149/Pinned.lean`.
2. A Python check that `Challenge.lean` copies the three `SimpleGraph` definitions of `Erdos149/Pinned.lean` and the ten project definitions word for word, and that the thirteen statements are identical in `Challenge.lean`, `Solution.lean` and the backing `*_thm` theorems of the project files.
3. `lake exe cache get` (only when `.lake/packages/mathlib/.lake/build` is absent), then `lake env lean Challenge.lean` — must elaborate with exactly thirteen `declaration uses 'sorry'` warnings and no other diagnostic.
4. `python3 scripts/lean_gate.py` on `Erdos149.Six`, `Erdos149.Seven` and `Solution` with the thirteen backing theorems and the thirteen public theorems (`Erdos149.degree_six`, `Erdos149.degree_seven`, `Erdos149.seven_no_triangle`, `Erdos149.seven_triangle_free`, `Erdos149.regular_reduction`, `Erdos149.six_irregular`, `Erdos149.six_girth`, `Erdos149.girth_component`, `Erdos149.six_no_triangle`, `Erdos149.six_triangle_free`, `Erdos149.fan_exists`, `Erdos149.spoke_complete`, `Erdos149.triangle_component`), performing source scan, `lake build`, manifest pin check, `leanchecker` kernel replay across all 22 local modules, and out-of-band axiom audit of the 26 declarations confirming ONLY `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, zero `admit`, zero `native_decide` in `Solution.lean` and everything it imports).
5. `lake env lean scripts/lean/CheckStatement.lean` — confirms in the Lean kernel (by declarations the kernel has to accept) that `Erdos149.degree_six` is a theorem whose type is definitionally equal to `∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ 6 → G.strongChromaticIndex ≤ 56`, and that `Erdos149.degree_seven` is a theorem whose type is definitionally equal to the same statement with `7` and `79`, and that their axioms are among `propext`, `Classical.choice` and `Quot.sound`.

Optional, on a machine with the toolchain's second kernels: `lake comparator --config comparator.json` must print `Your solution is okay!`, and `bash scripts/second_kernel.sh` replays the exported theorems with `con-ron` and `nanoda`, checking every exit code, the success reports, one justified line per compared theorem, and a negative control that must be rejected; it exits non-zero if any expectation fails.

GitHub Actions executes `bash verify.sh` on every push to `main`, tag `v*`, and pull request (`.github/workflows/verify.yml`). A push to `main` also runs Palomar's mechanical preflight (`.github/workflows/palomar-preflight.yml`), which is advisory and is not a registry submission.

## Prior work

Checked on **20 December 2026** across `teorth/erdosproblems`, `erdosproblemaday.com/problem/149`, `google-deepmind/formal-conjectures`, the Palomar Registry (`data.palomar-registry.org`), arXiv, Hexagon, Zenodo, GitHub, and web search, and rechecked on **21 December 2026** (GitHub repositories and code, Zenodo, Palomar, arXiv, `formal-conjectures` pull requests and the tracker; the `erdosproblems.com` page was not requested). The recheck found no Lean proof of a bound below $61$ at $\Delta = 6$ and one item not listed before (Cheng–Wang, large $\Delta$ only); it was repeated on **24 December 2026** for the degree-$7$ result, with every source answering and nothing new below $84$ at $\Delta = 7$ (the only changed rows were a bulk alias table and a written account of partial results on bounded-size components with no formalization); the arXiv records of `arXiv:2609.33945` ($\le 57$ at $\Delta \le 6$) and `arXiv:2612.00031` were read again and match the text below. Prior works are cited neutrally without judging correctness:

- **Conjecture & classical baselines:** P. Erdős and J. Nešetřil (1985; Erdős 1988) and R. J. Faudree, A. Gyárfás, R. H. Schelp, and Zs. Tuza (1989/1990) conjectured $\chi'_s(G) \le \frac{5}{4}\Delta^2$ for even $\Delta$ ($45$ at $\Delta = 6$, attained by the $3$-blow-up of $C_5$) and $\frac{1}{4}(5\Delta^2 - 2\Delta + 1)$ for odd $\Delta$. At $\Delta = 6$, greedy coloring of $L(G)^2$ gives $\chi'_s(G) \le 2\Delta^2 - 2\Delta + 1 = 61$, and Brooks's theorem reduces this to $60$.
- **Unrestricted $\Delta \le 6$ bound $57$ (Runze Wang, September 2026):** R. Wang, *Strong edge coloring of graphs with maximum degree $6$* ([`arXiv:2609.33945`](https://arxiv.org/abs/2609.33945), 27 September 2026), proves $\chi'_s(G) \le 57$ for every graph $G$ with $\Delta(G) \le 6$, improving the previous unrestricted bound of $60$. Our Lean 4 theorem `Erdos149.degree_six` gives an independent, machine-checked proof of $\chi'_s(G) \le 56$, strictly improving the arXiv bound of $57$.
- **Unrestricted explicit finite-degree preprint claiming $55$ at $\Delta = 6$ and $78$ at $\Delta = 7$ (Tomás Correia, 19 December 2026):** T. Correia, *Explicit Finite-Degree Bounds for the Strong Chromatic Index of General and Bipartite Graphs* ([`zenodo:25408224`](https://zenodo.org/records/25408224), DOI `10.5281/zenodo.25408224`, 19 December 2026; companion repo `Toolbloxindex/solved-problems`), is a prose preprint with a Python verification suite and no proof-assistant formalization (formalization and independent human specialist review are both listed as pending). It claims $\chi'_s(G) \le \min(2d^2 - 3d + \mathbf{1}_{d \le 16}, \lfloor 191 d^2 / 100 \rfloor)$ for all $d \ge 5$, specifically $36$ at $d = 5$, $55$ at $d = 6$, and $78$ at $d = 7$, and it lists the unrestricted explicit bounds known for $\Delta \ge 4$ as $21$ at $\Delta = 4$, $37$ at $\Delta = 5$ (Zang, below), $57$ at $\Delta = 6$ (Wang, above) and $2\Delta(\Delta - 1)$ for $\Delta \ge 7$. This repository was developed independently of that preprint and does not use it; it gives complete, self-contained, Lean 4 kernel-verified proofs of $\chi'_s(G) \le 56$ for all $\Delta(G) \le 6$ and $\chi'_s(G) \le 79$ for all $\Delta(G) \le 7$ on standard axioms only. Against the preprint's figures the bounds $56$ and $79$ are each one above the claims $55$ and $78$; against the bounds that do not rest on that preprint, $56$ is one below Wang's $57$ and $79$ is five below $84$.
- **Degree $5$ and girth at least $5$ (Chuanyun Zang, 3 October 2015):** C. Zang, *The Strong Chromatic Index of graphs with maximum degree $\Delta$* ([`arXiv:1510.00785`](https://arxiv.org/abs/1510.00785), a preprint), gives an algorithm that uses at most $2\Delta^2 - 3\Delta + 2$ colours for graphs of girth at least $5$, and proves that every graph of maximum degree $5$ has a strong edge-colouring with $37$ colours. The girth-$5$ stage of this repository (`Erdos149.girth_component`, used by `Erdos149.six_girth` and by `Erdos149.degree_seven`) proves the same bound $2d^2 - 3d + 2$ for $d$-regular components of girth at least $5$ ($56$ at $d = 6$, $79$ at $d = 7$) by the root-and-branch argument of Stage 2(a). It is an internal stage rather than a headline result, the repository does not rely on Zang's paper, and the two arguments have not been compared.
- **Sparse $\Delta \le 6$ graphs (Xiaolei Lu & Yong-De Feng, November 2026):** X. Lu and Y.-D. Feng, *On strong edge-coloring of graphs with maximum degree 6* ([`arXiv:2612.00031`](https://arxiv.org/abs/2612.00031), 24 November 2026), prove $\chi'_s(G) \le 45$ for graphs with $\Delta(G) \le 6$ under the additional sparsity assumption $\mathrm{mad}(G) < 26/5$.
- **Asymptotic and large-$\Delta$ bounds:** Classical asymptotic improvements by M. Molloy and B. Reed (1997), H. Bruhn and F. Joos (2018), M. Bonamy, T. Perrett, and L. Postle (2022), and E. Hurley, R. de Joannis de Verclos, and R. J. Kang (2022, $1.772\Delta^2$) were recently followed by E. Davey, E. Hurley, R. de Joannis de Verclos, R. J. Kang, and J. Volec ([`arXiv:2607.17421`](https://arxiv.org/abs/2607.17421), *Strong edge-colouring via local flag algebras*: $1.73\Delta^2$ for sufficiently large $\Delta$; the method is introduced in their companion paper [`arXiv:2607.12461`](https://arxiv.org/abs/2607.12461), *Local flag algebras*), R. Wang (`arXiv:2611.22031`, $1.6388\Delta^2$), J. Cheng and R. Wang ([`arXiv:2612.29989`](https://arxiv.org/abs/2612.29989), 18 December 2026: the conjectured bound for $\Delta \ge 1275$), `arXiv:2612.02357` ($1.3332\Delta^2$ for sufficiently large $\Delta$), R. I. Garcia, B. Lidický, and A. Methuku (`hexagon:2612.03776v1`, December 2026; `methuku-git-hub/erdos-nesetril-lean`, large $\Delta$), and Q. Peng and P. Wu (`zenodo:25033813` / `zxcipo753/erdos-nesetril-strong-chromatic-index-record`, December 2026, exact bound for $\Delta \ge 10^{1000}$ and explicit all-$\Delta$ error terms capped at $2\Delta^2$). None of these yields $\chi'_s(G) \le 56$ for unrestricted $\Delta \le 6$.
- **Small-$\Delta$ ($\Delta \le 4$) and strong-clique developments:** For $\Delta \le 3$, L. D. Andersen (1992) and P. Horák, Q. He, and W. T. Trotter (1993) proved $\chi'_s(G) \le 10$. For $\Delta \le 4$, D. W. Cranston (2006) proved $\le 22$ and M. Huang, M. Santana, and G. Yu (2018) proved $\le 21$. For strong cliques $\omega(L(G)^2)$, H. Kumar, B. Mohar, and S. Pragada ([`arXiv:2607.02698`](https://arxiv.org/abs/2607.02698), July 2026; highlighted in [`erdosproblemaday.com/day/149-degree4-strong-clique-20`](https://erdosproblemaday.com/day/149-degree4-strong-clique-20), August 2026) proved $\omega(L(G)^2) \le \frac{2607}{1987}\Delta^2$, giving $\omega(L(G)^2) \le 20$ at $\Delta = 4$; `arXiv:2611.38638` (November 2026) addresses the Faudree–Gyárfás–Schelp–Tuza strong-clique conjecture for multigraphs. Recent December 2026 $\Delta = 4$ works include G. Kumar ([`zenodo:25085052`](https://zenodo.org/records/25085052) / `hapybeing/erdos-nesetril-delta4-theorems`, fractional stability and structural reductions), `James-Software/erdos-149` (Lean 4 cut-gluing and $\Delta \le 4$ reductions), and P. Wu and Q. Peng (`zenodo:25164230` / `zxcipo753/erdos-nesetril-conjecture-maximum-degree-four`, $\chi'_s(G) \le 20$ at $\Delta \le 4$).
- **Other formalizations & registries:** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/149.lean) (PR #6665, merged 14 December 2026) provides the pinned Lean 4 definitions and problem statement. No matching $\Delta \le 6$ or $\Delta \le 7$ formalization appeared in the Palomar Registry search API on 20 December 2026 or on 24 December 2026.

## AI assistance & review

Proof discovery and Lean 4 formalization were developed with Codex, followed by independent blind mathematical review (no objection found), independent blind Lean statement fidelity audit (pass, zero critical or major issues), upstream byte-for-byte definition check (`scripts/check_upstream.py`), `leanchecker` kernel replay across all 20 proof modules, out-of-band axiom audit across the 10 headline declarations (`scripts/lean_gate.py`), and explicit kernel definitional-equality statement verification (`scripts/lean/CheckStatement.lean`). The version 0.2.0 port to Lean v4.37.0 and the module system, the `Challenge.lean`/`Solution.lean` pair and the registry metadata were made by a GLM 5.4 session; they were checked by the same mechanical gate and by the textual identity check in `verify.sh`, and no separate agent statement check was made of them. For version 0.3.0, a further GLM 5.4 session found and formalized the degree-$7$ step after testing it on small cases with exact arithmetic and planted faults; on 24 December 2026 two independent cross-family reviews of version 0.3.0 by Gemini sessions (a proof-blind statement check and a blind adversarial review) found no objection to the mathematics or the Lean proofs, replayed the gate, the Comparator and both second kernels themselves, and raised documentation and metadata items only, which were corrected without touching any Lean statement or proof body. No human expert has reviewed the Lean source. Versions 0.1.0 to 0.3.0 were reviewed and authorized for publication by Nicolas Fernando Martini ([@rolottr](https://github.com/rolottr)).

## Citation

See [`CITATION.cff`](CITATION.cff).

## Changes in 0.2.0

- Ported the project from Lean and Mathlib `v4.34.1` to `v4.37.0` (Palomar's supported toolchain floor is `v4.35.0-rc2`) and to Lean's module system: every Lean file starts with `module`, every import is public, and every file exports its declarations with `@[expose] public section`; `scripts/lean/GateAudit.lean` and `scripts/lean/DeclsDump.lean` make `main` public for `lean --run`. Two core renames of v4.37.0 were applied (`if_pos`/`if_neg` became `ite_eq_left`/`ite_eq_right` in `Transversal.lean` and `Exchange.lean`). The linters that are new in v4.37.0 reported thirteen items, all fixed without touching a proof body: nine theorems and lemmas (`to_index`, `colour_last`, `saved`, `regular_closed`, `hits_card`, `mass_mono`, `mass_erase`, `two`, `add_light`) now `omit` instance variables that their statements do not use (their statements lose only unused `[Fintype V]`, `[DecidableEq V]` or `[DecidableRel G.Adj]` binders and are otherwise the same), and four unused hypotheses keep their positions under `_`-prefixed names (`_h` in `saved`, `_sub` in `few_edges`, `_ha` and `_hx` in `private_fresh`). The statements of the ten headline theorems and all proof bodies are otherwise unchanged; a normalized diff of every Mathlib name the proofs use between the two Mathlib checkouts showed no change of statement. `scripts/lean/CheckStatement.lean` now makes its kernel check with declarations that the kernel has to accept, instead of a `#eval` that read the environment: under the module system of v4.37.0, the environment of a running `#eval` presents imported theorems without their proofs, so the old lookup could not see `Erdos149.degree_six` as a theorem. The build now has no warnings other than the ten `sorry` of `Challenge.lean`.
- Added `Challenge.lean` (Mathlib-only: the three pinned `SimpleGraph` definitions, the ten project definitions the statements reach, and the ten headline statements with `sorry`), `Solution.lean` (proves them from the project files), `comparator.json`, a root `formalization.yaml` (replacing the `palomar/` draft) and the Palomar preflight workflow.
- The ten headline theorems keep their public names `Erdos149.degree_six`, `Erdos149.regular_reduction`, `Erdos149.six_irregular`, `Erdos149.six_girth`, `Erdos149.girth_component`, `Erdos149.six_no_triangle`, `Erdos149.six_triangle_free`, `Erdos149.fan_exists`, `Erdos149.spoke_complete` and `Erdos149.triangle_component`, now declared in `Solution.lean`; their proofs are `degree_six_thm` (`Erdos149/Six.lean`), `regular_reduction_thm` (`Components.lean`), `six_irregular_thm` (`Order.lean`), `girth_component_thm` and `six_girth_thm` (`Girth.lean`), `six_no_triangle_thm` and `six_triangle_free_thm` (`Square.lean`), `fan_exists_thm`, `spoke_complete_thm` and `triangle_component_thm` (`Triangle.lean`), with the same statements as before.
- `verify.sh` additionally checks the definition and statement identity between `Challenge.lean`, `Solution.lean` and the project files, elaborates `Challenge.lean` (exactly ten `sorry` warnings), and runs the gate on `Solution` as well (20 audited declarations).
- `lakefile.toml`: `defaultTargets` name the module `Erdos149.Six` together with `Challenge` and `Solution`, so that a plain `lake build` does not look for a root module `Erdos149.lean`.
- Corrected the author metadata to Nicolas Fernando Martini (the 0.1.x files carried a wrong name).

The mathematics is unchanged. The informal account under *Mathematical proof* was rewritten on 21 December 2026 (see the note at the top).

## Changes in 0.3.0

- Added `Erdos149/Seven.lean` (degree 7) and the three public theorems `Erdos149.degree_seven`, `Erdos149.seven_no_triangle` and `Erdos149.seven_triangle_free` in `Solution.lean`, with their statements in `Challenge.lean` and their names in `comparator.json`. The twenty proof modules of 0.2.0 and their theorems are unchanged.
- `verify.sh` checks thirteen identical statements, exactly thirteen statement holes in `Challenge.lean`, the gate on `Erdos149.Seven` as well, the axioms of 26 declarations, and the kernel statement check of `Erdos149.degree_seven`. `scripts/second_kernel.sh` is an optional `con-ron`/`nanoda` replay that checks every exit code, the success reports, one justified line per compared theorem and the negative control, and exits non-zero if any expectation fails. The Palomar preflight workflow is pinned to `PalomarRegistry/PalomarSubmission@063828e4` (24 December 2026) with the request id `pal149pref02`.
- The mathematics of the new module was tested on small cases with exact arithmetic and planted faults before the Lean was written; that record lives in the authors' working repository and is not part of this one. The 0.3.0 extension was made by a GLM 5.4 session and passed the same mechanical checks as 0.2.0.
- On 24 December 2026 two independent cross-family reviews of 0.3.0 (a proof-blind statement check and a blind adversarial review) found no objection to the mathematics or the Lean proofs and raised documentation and metadata items only. They are incorporated here: the summaries of the parameterized theorems state the ambient maximum-degree hypothesis and name `(d, k) = (6, 56)` and `(7, 79)` as their applications; the precoloured set of the triangle argument is described as `d - 4` edges (a pair at `d = 6`, a triple at `d = 7`); the conjectured value at odd maximum degree is stated by the odd-degree formula; Zang (2015) is cited for the girth-$5$ bound `2d^2 - 3d + 2` and for `37` at `Δ = 5`; and the registry metadata lists all twenty-one modules and thirteen compared theorems. No Lean statement or proof body changed in this documentation pass.

## License

Copyright 2026 Nicolas Fernando Martini. Original code, verification scripts, and Lean 4 proofs are licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
