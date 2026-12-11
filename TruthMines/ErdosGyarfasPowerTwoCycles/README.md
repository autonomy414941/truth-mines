# Sub-Double Edge Density and Sharpened `C₄`-Free Degeneracy Bounds for Minimal Counterexamples to the Erdős–Gyárfás Conjecture

## Problem Statement and Prior Frontier

In 1995, Paul Erdős and András Gyárfás (**Erdős Problem #64**; Erdős, *Discrete Math.* 165–166 (1997), 227–231) conjectured that every finite simple graph $G = (V, E)$ of minimum degree $\delta(G) \ge 3$ contains a cycle whose length is a power of two ($2^k$ for some $k \ge 2$).

For a minimal counterexample $G = (V, E)$ of order $n = |V|$ and size $m = |E|$ (minimizing $(n, m)$ lexicographically among all counterexamples), let $L = \{v \in V : d_G(v) = 3\}$, $H = \{x \in V : d_G(x) \ge 4\}$, $\ell = |L|$, $h = |H|$, and $L_i = \{v \in L : |N_G(v) \cap H| = i\}$ for $i \in \{0, 1, 2\}$:

- **Avery Carr (`arXiv:2605.22844`, May 2026)** proved that $H$ is an independent set, every vertex has a degree-$3$ neighbor, and $\ell \ge \frac{4}{7} n$.
- **Guillaume Ducoffe and Bogdan Dumitru (`arXiv:2609.28594`, September 2026)** introduced the length-$2$ doubling multigraph $M$ on $H$ (whose edge set corresponds to $L_2$), showed that $M$ is simple, $2^k$-cycle-free, and $2$-degenerate, and applied the generic $2$-degenerate bound $|E(M)| \le 2h - 3$ to deduce:
  1. **Edge-density bound (Theorem 3.3)**: $m \le 2n - 2$.
  2. **Doubling and degree-$3$ bounds (Lemma 3.6 & Theorem 3.7, SAT constraints `(C₂)` and `(C₃)`)**: $|L_2| \le \max(0, 2h - 3)$ and $\ell \ge \frac{2}{3} n + 1$ ($3h + 3 \le n$).
  3. **Open Problems (Section 6, *Perspectives*)**: Ducoffe and Dumitru asked for improved upper bounds on the edge density $m$ below $2n$ (exploiting Theorem 3.9 that $G$ contains no $2^j$-subdivision of a multigraph of minimum degree $\ge 3$) and sharper bounds on $h$ and $|L_2|$ to accelerate exhaustive counterexample searches.

## Verified Results and Architecture

- **`CFourFreeDegeneracy.lean`** (compiled, `0 sorry`, `0 native_decide`):
  1. **Walk-to-four-cycle bridge (`hasFourCycle_imp_hasPowerOfTwoCycle`)**: constructs an explicit `SimpleGraph.Walk.IsCycle` of length $4 = 2^2$ from any $4$-cycle witness.
  2. **Sharp minimum order (`cFourFree_minDegree_three_card_ge_ten`)**: proves unconditionally that every nonempty $C_4$-free finite simple graph with minimum degree $\ge 3$ has order $n \ge 10$ (tight at the Petersen graph on $10$ vertices).
  3. **Turán ceilings and $C_4$-free $2$-degenerate edge bounds (`cFourFree_card_four_edges_le_four`, `cFourFree_card_six_edges_le_seven`, `cFourFree_twoDegenerate_edges_le_two_mul_sub_four`, `cFourFree_twoDegenerate_edges_le_two_mul_sub_five`)**: proves $\operatorname{ex}(4, C_4) \le 4$ and $\operatorname{ex}(6, C_4) \le 7$ via neighborhood matching + distance-$2$ injection bounds, and peels $2$-degeneracy down to $4$ and $6$ vertices to prove $|E(M)| \le 2h - 4$ for all $h \ge 4$ and $|E(M)| \le 2h - 5$ for all $h \ge 6$—strictly sharpening the generic $2h - 3$ bound on every $C_4$-free $2$-degenerate graph (including both $G \setminus v$ and the doubling graph $M$ on $H$).
- **`DyadicSubdivisionDensity.lean`** *(in progress for Ready promotion)*:
  - Packs internally vertex-disjoint length-$4$ ($2^2$-subdivision) paths across the max-degree-$\le 2$ induced subgraph $G[L_1]$ together with $L_2$-boundary extensions (`r ≤ 3 B(P_r) + b₀(P_r)`), eliminates $C_3, C_4, C_8$ cycle components of $G[L_1]$, bounds $C_5$ components against the degree-$4$ rescue budget of $H_4 = \{x \in H : d_G(x) = 4\}$, and breaks the $2n$ edge-density barrier with $109\,m \le 209\,n - 290$ ($m \le \frac{209}{109}n - \frac{290}{109} \approx 1.91743\,n$), together with $|L_2| \le 2h - 5$ and $3h + 5 \le n$ for $h \ge 6$.
- **`Questions.lean`**: `#frontier` registration of `ErdosGyarfasConjecture`.
