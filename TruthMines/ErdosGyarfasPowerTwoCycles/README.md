# Sub-Double Edge Density and Sharpened `C₄`-Free Degeneracy Bounds for Minimal Counterexamples to the Erdős–Gyárfás Conjecture

## Problem Statement and Prior Literature

In 1995, Paul Erdős and András Gyárfás (**Erdős Problem #64**; Erdős, *Some old and new problems in various branches of combinatorics*, *Discrete Mathematics* 165–166 (1997), 227–231) conjectured that every nonempty finite simple graph $G = (V, E)$ of minimum degree $\delta(G) \ge 3$ contains a cycle whose length is a power of two ($2^k$ for some $k \ge 2$).

For a minimal counterexample $G = (V, E)$ of order $n = |V|$ and size $m = |E|$ (minimizing $(n, m)$ lexicographically over all counterexamples), let $L = \{v \in V : d_G(v) = 3\}$, $H = \{x \in V : d_G(x) \ge 4\}$, $\ell = |L|$, $h = |H|$, $H_4 = \{x \in H : d_G(x) = 4\}$, $H_5 = \{x \in H : d_G(x) \ge 5\}$, and $L_i = \{v \in L : |N_G(v) \cap H| = i\}$ for $i \in \{0, 1, 2\}$:

- **Avery Carr** (*Every Minimal Counterexample to the Erdős–Gyárfás Conjecture is Predominantly Cubic*, `arXiv:2605.22844v1`, May 2026) proved that $H$ is an independent set, every vertex in $L$ has a neighbor in $L$, and $\ell \ge \frac{4}{7} n$.
- **Guillaume Ducoffe and Bogdan Dumitru** (*Towards a more structured search for Erdős–Gyárfás counter-examples*, `arXiv:2609.28594v1`, September 2026) introduced the length-$2$ doubling graph $M$ on $H$ (whose edges correspond to $L_2$), proved that $G$ contains no $2^j$-subdivision ($j \ge 1$) of a multigraph of minimum degree $\ge 3$ (Theorem 3.9), and applied the generic $2$-degenerate bound $|E(M)| \le 2h - 3$ to deduce:
  1. **Edge-density bound (Theorem 3.3)**: $m \le 2n - 2$.
  2. **Doubling and degree-$3$ bounds (Lemma 3.6 & Theorem 3.7, SAT constraints `(C₂)` and `(C₃)`)**: $|L_2| \le \max(0, 2h - 3)$ and $\ell \ge \frac{2}{3} n + 1$ ($3h + 3 \le n$).
  3. **Density Question (Section 6, *Perspectives*, p. 12)**: Ducoffe and Dumitru ask whether every minimal counterexample satisfies $m \le \frac{3}{2} n + o(n)$, and discuss sharpening the structural bounds on $h$, $|L_2|$, and $m \le 2n - 2$ via $2^j$-subdivision packing.

## Verified Main Theorems

All proofs are pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Module | Main Declaration | Verified Statement | Improvement over Prior Art |
| :--- | :--- | :--- | :--- |
| `C4FreeDegeneracy.lean` | `c4Free_minDegree_3_card_ge_10` | Unconditional $n \ge 10$ for every nonempty $C_4$-free graph with $\delta(G) \ge 3$ | Tight at the Petersen graph ($n = 10$) |
| `C4FreeDegeneracy.lean` | `c4Free_degeneracy2_edges_le_2_mul_sub_5` | $\lvert E(M)\rvert \le 2\lvert V(M)\rvert - 4$ ($\lvert V\rvert \ge 4$) and $\lvert E(M)\rvert \le 2\lvert V(M)\rvert - 5$ ($\lvert V\rvert \ge 6$) for every $C_4$-free $2$-degenerate graph $M$ | Sharpens generic $2\lvert V\rvert - 3$ via $\operatorname{ex}(4, C_4) \le 4$ and $\operatorname{ex}(6, C_4) \le 7$ |
| `SubdivisionReductions.lean` | `exists_minimalErdosGyarfasCounterexample` | Lexicographically minimal $(n, m)$ counterexample exists whenever $\neg\text{ErdosGyarfasConjecture}$ | Kernel-verified non-vacuity of minimal-counterexample reductions |
| `SubdivisionReductions.lean` | `dyadic_subdivision_card_bounds` | Any $k$ pairwise internally disjoint $2^j$-subdivision blocks ($j \ge 1$) on $S \subsetneq V$ satisfy $k = 0$ ($\lvert S\rvert \le 1$), $k \le 2\lvert S\rvert - 3$ ($\lvert S\rvert \ge 2$), $k \le 2\lvert S\rvert - 4$ ($\lvert S\rvert \ge 4$), $k \le 2\lvert S\rvert - 5$ ($\lvert S\rvert \ge 6$) | Formalizes and sharpens Ducoffe–Dumitru Theorem 3.9 |
| `SubdivisionReductions.lean` | `minimal_counterexample_lowDeg2_le_sub_5` | $\lvert L_2\rvert \le 2h - 4$ ($h \ge 4$) and $\lvert L_2\rvert \le 2h - 5$ ($h \ge 6$) | Improves Ducoffe–Dumitru Lemma 3.6 / `(C₃)` ($\lvert L_2\rvert \le 2h - 3$) |
| `SubdivisionReductions.lean` | `minimal_counterexample_highDeg_3_mul_add_5_le` | $3h + 5 \le n$ and $2n + 5 \le 3\lvert L\rvert$ whenever $h \ge 6$ or $n \ge 20$ | Improves Ducoffe–Dumitru Theorem 3.7 / `(C₂)` ($3h + 3 \le n$) |
| `DyadicSubdivisionDensity.lean` | `minimal_counterexample_edge_density_sub_double` | $109\,m + 290 \le 209\,n$ ($m \le \frac{209}{109}n - \frac{290}{109} \approx 1.91743\,n$) for every minimal counterexample, and $109\,m + 483 \le 209\,n$ for $h \ge 6$ | Improves $m \le 2n - 2$ (Ducoffe–Dumitru Theorem 3.3) toward the §6 question $m \le \frac{3}{2}n + o(n)$ (leading slope $\frac{3}{2} + \frac{91}{218}$, so a linear gap remains) |
| `DyadicSubdivisionDensity.lean` | `minimal_counterexample_bipartite_edge_density` | $10\,m + 29 \le 19\,n$ ($m \le 1.90\,n - 2.9$) for every bipartite minimal counterexample (`G.IsBipartite`), and $10\,m + 48 \le 19\,n$ for $h \ge 6$ | Improves $m \le 2n - 2$ to $1.90\,n - 2.9$ on bipartite counterexamples toward the §6 question |
| `Questions.lean` | `erdosGyarfasConjecture_iff_no_sub_double_counterexample` | Exact logical equivalence (`↔`) reducing `ErdosGyarfasConjecture` to the sub-double regime | Assumption-free `#frontier` reduction |

## Proof Outline for `109 m + 290 ≤ 209 n`

1. **Small-$h$ cases**: For $h = 0$, $G$ is cubic ($2m = 3n$, $n \ge 10$). For $h = 1$, $H = \{x\}$ has $L_2 = \emptyset$ and $d(x) = \lvert L_1\rvert$; $C_4$-freeness around $x$ forces $1 \le \text{deg}_R(u)$ for all $u \in N(x)$ and $\text{deg}_{N(x)}(z) \le 1$ for all $z \in R = V \setminus (\{x\} \cup N(x))$, yielding $2\lvert L_1\rvert + 1 \le n$ and $4m + 7 \le 7n$.
2. **Global $L_1$-chain peeling + $L_2$-cap extension ($h \ge 2$)**: Every $u \in L_1$ has $\text{deg}_{L}(u) = 2$ (hence $\text{deg}_{L_1}(u) \le 2$ and $\text{deg}_{L_0}(u) + \text{deg}_{L_1}(u) + \text{deg}_{L_2}(u) = 2$), while every $z \in L_2$ has $\text{deg}_{L}(z) = 1$ (so disjoint subsets of $L_1$ have disjoint $L_2$-neighborhoods).
   - **Path components $C$ of $G[L_1]$**: Extending the endpoints of $C$ into $N_{L_2}(C)$ whenever they lack an $L_0$-edge and greedily slicing into $3$-vertex paths extracts $B_p(C)$ pairwise disjoint length-$4$ ($2^2$) subdivision blocks on $H$ inside $C \cup N_{L_2}(C)$ with $\lvert C\rvert \le 3 B_p(C) + \sum_{u \in C} \text{deg}_{L_0}(u)$—completely eliminating any $+\lvert L_2\rvert$ boundary loss. Summing over all path components yields $\ell_{1p} \le 3 B_p + 3\ell_0$.
   - **Cycle components $C$ of $G[L_1]$**: Triangles ($r = 3$) are impossible because $C_4$-freeness forces $\text{deg}_C(x) \le 1$ for all $x \in H$, leaving $\delta(G \setminus C) \ge 3$ and contradicting minimality. Cycles of lengths $r = 4$ and $r = 8$ are power-of-two cycles. Every cycle of length $r \ge 6$ with $r \ne 8$ yields $\lfloor r / 3 \rfloor$ blocks on $H$ satisfying $3r \le 11 \lfloor r/3 \rfloor$ (and $2r \le 7 \lfloor r/3 \rfloor$ when $r$ is even).
   - **Pentagon ($r = 5$) $(H_4, H_5)$ rescue budget**: $C_4$-freeness forces $\text{deg}_C(x) \le 2$ for all $x \in H$, so minimality of $G \setminus C$ forces a vertex $a \in H_4$ adjacent to two consecutive vertices $(v_0, v_1)$ of $C$. The complementary triple $[v_2, v_3, v_4]$ forms a length-$4$ block on $H$. Either an endpoint of $[v_2, v_3, v_4]$ attaches to $H_4$ (consuming $\ge 3$ incident $H_4$-edges, counted in $q_{5,4}$) or both endpoints attach to $H_5$ (consuming $\ge 2$ incident $H_4$-edges and forming an internal-to-$C$ length-$4$ subdivision block on $H_5$, counted in $q_{5,5}$). Thus $3 q_{5,4} + 2 q_{5,5} \le 4 h_4$ and $q_{5,5} \le 2 h_5$.
3. **Integer Farkas closure**: Combining $\ell_2 + 3 \le 2(h_4 + h_5)$, $B_p + q_{5,4} + q_{5,5} + B_o + 3 \le 2(h_4 + h_5)$, $\ell_{1p} \le 3 B_p + 3\ell_0$, $3\ell_{1co} \le 11 B_o$, $3 q_{5,4} + 2 q_{5,5} \le 4 h_4$, and $q_{5,5} \le 2 h_5$ with weights $(127, 66, 18, 6, 8, 8)$ yields $218 m + 579 \le 418 n$, and parity gives $109 m + 290 \le 209 n$ (and $109 m + 483 \le 209 n$ when $h \ge 6$).

## Short cycles in triangle-free polyhedral toroidal maps

[`TriangleFreeSurfaceToroidalProof.lean`](TriangleFreeSurfaceToroidalProof.lean)
proves `toroidal_target_theorem : ToroidalTargetConjecture`: every
nonempty connected finite triangle-free simple graph of minimum degree
at least three with a polyhedral orientable toroidal rotation system has
a simple cycle of length **4, 8, or 16**. "Polyhedral" here means that
face boundaries are simple and that distinct faces meet in the empty set,
one vertex, or a single edge together with its endpoints.
The more general theorem
`CyclicNeighbors.polyhedral_nonnegative_euler_has_dyadic` allows any
nonnegative Euler characteristic.

The proof counts the charge actually sent and received by vertices and
faces. Zero total charge restricts the possible face sizes to 5, 6, and 7.
A neutral noncubic vertex would have degree four, with alternating
pentagons and hexagons. Two exterior hexagons at its rim force edges that
create an eight-cycle. This leaves the
[cubic proof](TriangleFreeSurfaceCubicProof.lean), where the 7/7/6
annulus and all-hexagonal cases are handled by actual facial paths and
the translation subgroup of the hexagonal dart relations.

The proof uses no external computation and has passed the author-side
Lean build and compiled standard-axiom audit. No independent review of
this full-degree revision is claimed.

### Scope and prior work

[Rehwaldt, Theorem 3(a) and §5.1](https://github.com/lollipoll/erdos-gyarfas/blob/0e7a881/paper1_planar/manuscript/planar_eg.tex)
claims the same lengths for all triangle-free planar graphs of minimum
degree three; [Klaise](https://hexagonmath.org/pdf/2612.03434v1#page=1)
formalizes a power-of-two-cycle result for all cubic planar graphs.
No planar novelty is claimed.
[Gebendorfer](https://doi.org/10.5281/zenodo.18349779) treats honeycomb
toroidal graphs of girth six. The checked theorem does not assume
honeycomb structure, cubicity, or girth six, but does require the
polyhedral rotation system above. It does not settle arbitrary toroidal
embeddings or unrestricted [Erdős Problem 64](https://www.erdosproblems.com/64).
