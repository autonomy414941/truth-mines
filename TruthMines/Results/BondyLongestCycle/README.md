# Bondy's 1980 Longest-Cycle Conjecture (Minimum-Degree Version) for $k = 4$ (All $n$)

This directory contains a complete, self-contained Lean 4 formalization (zero `sorry`, zero custom
axioms, standard axioms `[propext, Classical.choice, Quot.sound]` only) of the minimum-degree form
of **Bondy's 1980 longest-cycle theorem for $k = 4$ and every finite graph order $n$**, in both
Ma–Ning–Zhao's local $4$-triple-system form and the global $4$-connected form.

## Main Theorems

- **`local_bondy_longest_cycle_four`** ([`Solution.lean`](Solution.lean), proved in [`Main.lean`](Main.lean)):
  For every finite simple graph $G$ on $V$, every $4$-triple system $(G, C, H)$ (`IsTripleSystem G cyc comp 4`),
  and every `degBound : ℕ` satisfying $\forall v \in H,\; d_G(v) \ge \text{degBound}$ and
  $|V| + 12 \le 5 \cdot \text{degBound}$, every simple path in $H$ has at most $3$ vertices
  (`maxPathVertices G comp ≤ 3`). Note that `IsTripleSystem` does not require global connectivity of
  $G$ (making the Lean statement slightly broader than Ma–Ning–Zhao Definition 2.1, and equivalent
  over all finite orders by restricting to the component containing $C \cup H$).
- **`global_bondy_longest_cycle_four`** and **`global_bondy_longest_cycle_four_minDegree`**
  ([`Solution.lean`](Solution.lean), proved in [`Main.lean`](Main.lean)):
  For every $4$-connected finite simple graph $G$ on $V$ with $|V| + 12 \le 5 \cdot \delta(G)$
  and every longest cycle $C$ of $G$, every simple path in $G - V(C)$ has at most $3$ vertices.

## Attribution and Mathematical Context

- **Bondy (1980)** formulated the original conjecture in Ore-type degree-sum form
  ($\sigma_{k+1}(G) \ge n + k(k-1)$); the minimum-degree specialization asks that every
  $k$-connected $n$-vertex graph with $\delta(G) \ge \frac{n + k(k-1)}{k+1}$ satisfy
  $p(G - V(C)) \le k - 1$ for every longest cycle $C$.
- **Fan (1990)** (*J. Combin. Theory Ser. B* 49(2)) proved the average-degree path theorem for
  $2$-connected graphs and a stronger average-degree local circumference bound implying
  $|C| \ge 4(\delta_G(H) - 2)$ at $k = 4$. **Jung (1990)** (*Topics in Combinatorics and Graph
  Theory*) and **Jung (2001)** (*LNCS* 2122) investigated degree-sum circumference bounds of the
  form $|C| \ge k(\delta - k + 2)$; **Nagayama (2003)** disproved Fan's average-degree conjecture
  for $k \ge 5$, and **Vumar–Jung (2005)** quoted the $k \le 6$ circumference bounds and studied
  connectivity-minus-one exceptions.
- **Ma, Ning, and Zhao (2026)** (`arXiv:2606.03696v1`) introduced the local $k$-triple-system
  formulation (Theorem 2.2 for $k \ge 2$) and proved Bondy's minimum-degree conjecture for all
  $n \ge 5k^2 + 7k$ via a DFS-tree short-path theorem (Theorem 6.1) and an average-degree
  Bondy–Jackson path theorem with one exception vertex (Theorem 4.1), using $n \ge 5k^2 + 7k$ to
  enforce $\delta_G(H) \ge 6k$ in their general local Jung bound. Combining Fan's (1990) local
  bound $|C| \ge 4(\delta_G(H) - 2)$ with Ma–Ning–Zhao's Theorem 6.1 at width $5$ already yields
  the minimum-degree $k = 4$ result for all orders $n$.
- Our contribution here is a **completely self-contained Lean 4 formalization** of the local and
  global $k = 4$ theorems for all $n$, proving Menger's theorem, Fan's average-degree theorem,
  Ma–Ning–Zhao Theorems 4.1 and 6.1, and the local circumference bound $|C| \ge 4(\delta_G(H) - 2)$
  from scratch without external circumference theorems.

## Module Structure

- [`GraphBasics.lean`](GraphBasics.lean): path/cycle/connectivity lemmas over the core definitions
  in [`Statement.lean`](Statement.lean), cyclic arc replacement, undirected Menger's theorem, Fan-Menger and
  König matching, subpath spacing, maximal strong attachments and cyclic segment counting, and the
  Minimal Cut-Component Lemma.
- [`AverageDegreePath.lean`](AverageDegreePath.lean): simultaneous strong induction proving Fan's
  average-degree path theorem and Ma–Ning–Zhao Theorem 4.1, through-path average-degree bound, and
  end-block contraction circumference bounds.
- [`DfsTree.lean`](DfsTree.lean): spanning DFS-tree construction extending a longest path,
  linked-set degree bounds, and the short-path cycle lower bound (Ma–Ning–Zhao Theorem 6.1).
- [`ShortPathBound.lean`](ShortPathBound.lean): complete local case analysis (`degBound ≥ 6`,
  short-path, biconnected and end-block, inner-block grafting, and low-circumference branches)
  and the `width = 5` final contradiction.
- [`Main.lean`](Main.lean): internal proof assembly for the local and global Bondy $k = 4$ theorems for all $n$.
- [`Statement.lean`](Statement.lean) / [`Solution.lean`](Solution.lean): core path, cycle, connectivity, and $k$-triple-system definitions, closed `Claim.*` statements, and public theorem exports (`localBondyLongestCycleFour_proved`, `globalBondyLongestCycleFour_proved`, `local_bondy_longest_cycle_four`, `local_bondy_longest_cycle_four_path`, `global_bondy_longest_cycle_four`, `global_bondy_longest_cycle_four_maxPathVertices`, `global_bondy_longest_cycle_four_minDegree`).
