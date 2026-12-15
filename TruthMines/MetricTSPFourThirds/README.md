# Metric TSP `4/3` Conjecture: Uniform `9`-Eulerian Domination for Third-Integral Points up to `n + 7` (`TruthMines.MetricTSPFourThirds`)

## Problem Statement, Canonical Model, and External Positioning

The **Metric TSP `4/3` Conjecture** (Tao's Optimization Problems [`75a`](https://github.com/teorth/optimizationproblems/blob/main/constants/75a.md); Palomar challenge [`PALOMAR-2026-09-26-000005`](https://github.com/troyjlee/tcs-formalizations), `DOI: 10.5281/zenodo.23341600`) asks whether for every $n \ge 3$, every symmetric metric $c$ on $K_n$, and every feasible point $x \in \mathrm{subtourLP}(n)$ of the Held–Karp subtour-elimination linear program, there exists a Hamiltonian cycle of cost at most $\frac{4}{3}\, c^\top x$.

In `Basic.lean`, `subtourLP n`, `IsMetric c`, `lpCost c x`, and `tourCost c w` match the standard Mathlib specification (`Palomar/TSPGap/Challenge.lean`):
- `edgeFinset n`: all $\binom{n}{2}$ off-diagonal unordered edges `s(u, v) : Sym2 (Fin n)` (`u ≠ v`).
- `subtourLP n`: nonnegativity `0 ≤ x e`, vertex degree `cutSum x {v} = 2` for all `v : Fin n`, and subtour-elimination `2 ≤ cutSum x S` across every nonempty proper cut `S ⊂ Fin n`.
- `IsMetric c`: nonnegativity `0 ≤ c e` and triangle inequality `c s(u, w) ≤ c s(u, v) + c s(v, w)`.
- Hamiltonian tours: `(w : (⊤ : SimpleGraph (Fin n)).Walk v v)` satisfying `w.IsHamiltonianCycle`.

### Positioning Against Closest Prior Results

1. **Optimal-LP small-support bounds vs. pointwise uniform Eulerian domination**: Villa, Vercesi, Barta, and Mastrolilli (*IPCO 2026*, `arXiv:2507.07003` for $|\mathrm{supp}(x)| \le n + 6$; Optimization Online Aug 2026 for $n + 8$) and Naser (`10.2139/ssrn.7395957`, Sep 2026 for $n + 8$) proved the $4/3$ integrality gap when an **optimal** LP solution has bounded support excess. Bounds assuming LP optimality do not automatically establish pointwise Eulerian convex-combination domination on $\mathrm{supp}(x)$ for arbitrary (non-optimal or non-extreme) feasible points $x \in \mathrm{subtourLP}(n)$, nor a bounded-denominator uniform cover.
2. **Bounded-denominator uniform core covers and Fischetti's Conjecture 8(ii)**: In the half-integral regime ($x_e \in \{0, \frac{1}{2}, 1\}$), Wang (`10.5281/zenodo.24630525`, Nov 2026, Theorem 7.7) proved uniform $3$-Eulerian domination up to $n + 11$. In the **third-integral regime** ($x_e \in \{0, \frac{1}{3}, \frac{2}{3}, 1\}$, where $9$ is the smallest denominator clearing $\frac{4}{3}\cdot\{\frac{1}{3}, \frac{2}{3}, 1\} = \{\frac{4}{9}, \frac{8}{9}, \frac{12}{9}\}$ to integers), Fischetti (*A proof of uniform 9-Eulerian 4/3-domination for third-integral ($\le n+6$) and compact 3-Eulerian certification for half-integral ($\le n+10$) TSP solutions*, `10.5281/zenodo.24960562`, Dec 2026) proved uniform $9$-Eulerian domination up to $|\mathrm{supp}(x)| \le n + 6$ (`508` cores, `15,902` split assignments) and formulated **Conjecture 8(ii)** (§6): every loopless weighted $6$-regular $6$-edge-connected third-integral core $K$ and every valid weight-$3$/weight-$3$ split assignment on $K$ admits a uniform $9$-Eulerian cover ($\sum_{r=1}^9 \chi^{T_r} \le 12 x$), explicitly posing excess $k \ge 7$ as open (and noting in §5 that `SEP(n)` and core contraction were not formalized in Lean).

## Headline Result: Resolution of Fischetti's Conjecture 8(ii) at Excess `k = 7` (`|supp(x)| ≤ n + 7`)

We resolve **Conjecture 8(ii)** at excess $k = 7$, proving uniform $9$-Eulerian $4/3$-domination ($\sum_{r=1}^9 \chi^{T_r} \le 12 x$ on $\mathrm{supp}(x)$, hence $\exists w,\, w.\mathrm{IsHamiltonianCycle} \wedge \mathrm{tourCost}(c, w) \le \frac{4}{3}\,\mathrm{lpCost}(c, x)$ for every `IsMetric c`) for **every** third-integral $x \in \mathrm{subtourLP}(n)$ ($n \ge 3$, extreme or non-extreme, optimal or non-optimal) with $|\mathrm{supp}(x)| \le n + 7$.

### Complete Reduction From Arbitrary `n ≥ 3` to the Finite Core Certificate

For any $n \ge 3$ and any third-integral $x \in \mathrm{subtourLP}(n)$ with $|\mathrm{supp}(x)| = n + k$ ($0 \le k \le 7$):

1. **Support Lower Bound & Base Case `k = 0` (`ThirdIntegralOnePathReduction.lean`, `ThirdIntegralBaseCaseZero.lean`)**:
   - `card_le_supportCard_of_isThirdIntegral`: `n ≤ (supportEdges n x).card` always.
   - `exists_hamiltonianCycle_four_thirds_of_supportCard_eq`: when `k = 0` (`|supp(x)| = n`), `x` is the `{0, 1}`-incidence vector of a single Hamiltonian cycle `w` satisfying `tourCost c w = lpCost c x ≤ (4 / 3) * lpCost c x` for every `IsMetric c`.
2. **Base Case `k = 1` Impossibility (`ThirdIntegralCoreReduction.lean`)**:
   - `supportCard_ne_add_one_of_isThirdIntegral`: for all $n \ge 3$, `(supportEdges n x).card ≠ n + 1`.
3. **`1`-Edge Forest Decomposition, Core Edge Counts, and Looplessness for `2 ≤ k ≤ 7` (`ThirdIntegralCoreReduction.lean`, `ThirdIntegralOnePathReduction.lean`, `ThirdIntegralEnumerationBounds.lean`)**:
   - `thirdWeight_deg_eq_six`, `six_le_thirdWeight_cut`, `thirdIntegral_vertex_profile`: scaled weights $3 x_e \in \{0, 1, 2, 3\}$ are $6$-regular and $6$-edge-connected; vertices have $d_3 \in \{0, 1, 2\}$, with $d_1 = d_2 = 0$ at internal $1$-path vertices ($d_3 = 2$), residual weight $d_1 + 2 d_2 = 3$ ($d_1 \in \{1, 3\}$) at $1$-path endpoints ($d_3 = 1$), and even $d_1 \in \{0, 2, 4, 6\}$ at unsubdivided vertices ($d_3 = 0$).
   - `no_closed_weightThree_component_of_lt_supportCard` & `weightThreeCard_lt_of_lt_supportCard`: for $k \ge 1$, the $1$-edge subgraph $(V, E_3)$ contains no closed $2$-regular component (hence decomposes into $p$ maximal $1$-paths and $q$ isolated vertices) and satisfies $|E_3| < n$ ($\nu := n - |E_3| = p + q \ge 1$).
   - `onePath_component_tight_cut_and_loopless`: every $1$-path component $S$ satisfies $S \ne V$ (ruling out $\nu = 1$ since $n \ge 3$), has tight scaled cut $\sum_{e \in \delta(S)} 3 x_e = 6$, and contains **zero** internal fractional edges ($3 x_e \in \{1, 2\}$), proving the contracted core $K$ on $\nu \ge 2$ vertices is **loopless**.
   - `core_edge_counts_of_isThirdIntegral` & `card_oneThirdEdges_ne_one_of_isThirdIntegral`: $|E_{2/3}| = 2\nu - k$, $|E_{1/3}| = 2k - \nu$, $\lceil k/2 \rceil \le \nu \le 2k$, and $|E_{1/3}| \ne 1$ (ruling out $\nu = 2k - 1$ for all $n \ge 3$).
   - `card_crossEdges_le_four_of_disjoint_le_two` & `pairwise_thirdWeight_le_three_of_disjoint_core_components`: at $\nu = 2$, simplicity of $K_n$ bounds $|E(K)| = 2 + k \le 4$ (forcing $k = 2$ uniquely); at $\nu \ge 3$, every pair of distinct core components has inter-component scaled weight $W(u, v) = 2 m_2 + m_1 \le 3$, proving that the $6$ loopless pair states `(0,0), (0,1), (0,2), (1,0), (0,3), (1,1)` are exhaustive.
4. **Dual-Enumerated Finite Core Certificate (`certificates/metric-tsp-four-thirds/`)**:
   - `verify.py` (exact `int` / `Fraction` arithmetic, zero floats, `python3 -E -B -O` safe) independently enumerates all non-isomorphic loopless $6$-regular $6$-edge-connected cores for $2 \le k \le 7$ via **Generator 1** (symmetry-pruned row-major $6$-state matrix backtracking) and **Generator 2** (Lovász $6$-regular $6$-edge-connected splitting-off from $3 K_3$ up to $\nu = 10$ + Tutte/Barnette–Grünbaum cubic $3$-edge-connected expansion, edge-doubling, and $Y$–$\Delta$ up to $\nu = 14$), verifying an exact $1$-to-$1$ match across all **`4,457` cores** (`k=2: 2`, `k=3: 4`, `k=4: 14`, `k=5: 65`, `k=6: 423`, `k=7: 3,949`).
   - Across all `4,457` cores, `verify.py` validates `4,887` uniform $9$-Eulerian covers (`4,304` at $k = 7$, with `3,876/3,949` universal) covering **100% of all `234,995` active weight-$3$/weight-$3$ split assignments** (`219,093` at $k = 7$) with even vertex degrees $\ge 2$, spanning connectivity, coordinatewise loads $\le 8$ on $E_{2/3}$ and $\le 4$ on $E_{1/3}$, and odd-incidence count $\ge 6$ at every active split.
5. **`1`-Path Parity Re-Insertion and Metric Closed-Walk Shortcutting (`ThirdIntegralCoreReduction.lean`, `ClosedWalkShortcutting.lean`)**:
   - `onePath_reinsertion_parity_and_load`: routing multiplicity $1$ when a contracted $1$-path's split has odd degree and $2$ when even restores even degree $\ge 2$ at all endpoints and internal vertices across all $53$ local parity states, and achieves cumulative $1$-edge load $\le 12$ across $9$ multigraphs iff at least $6$ multigraphs induce odd split degree.
   - `exists_hamiltonianCycle_le_closedChainCost` & `exists_hamiltonianCycle_four_thirds_of_nine_closedWalks`: Eulerian circuits of the $9$ lifted connected spanning multigraphs form $9$ loopless spanning closed vertex chains on `Fin n` with cumulative edge count $\le 12 x_e$, shortcutting under any `IsMetric c` to a Hamiltonian cycle `w` satisfying `tourCost c w ≤ (4 / 3) * lpCost c x`.

## Module Structure

- `Basic.lean`: `edgeFinset`, `cutEdges`, `cutSum`, `subtourLP`, `IsMetric`, `lpCost`, `tourCost`, cut-incidence lemmas, and `list_map_sum_eq_finset_count`.
- `CycleBijection.lean`: cyclic successor/predecessor on `Fin n`, `tourOfEquiv`, `tourCost_tourOfEquiv`, and `isHamiltonianCycle_tourOfEquiv`.
- `ChainTours.lean`: `chainCost`, append identities, and `exists_hamiltonianCycle_of_nodup_list`.
- `ClosedWalkShortcutting.lean`: `closedChainCost`, `closedChainEdgeCount`, `exists_hamiltonianCycle_le_closedChainCost`, and `exists_hamiltonianCycle_four_thirds_of_nine_closedWalks`.
- `ThirdIntegralCoreReduction.lean`: `IsThirdIntegral`, `thirdWeight`, `thirdIntegral_vertex_profile`, `supportCard_ne_add_one_of_isThirdIntegral`, and `onePath_reinsertion_parity_and_load`.
- `ThirdIntegralOnePathReduction.lean`: `weightEdges`, `card_le_supportCard_of_isThirdIntegral`, `core_edge_counts_of_isThirdIntegral`, `no_closed_weightThree_component_of_lt_supportCard`, `weightThreeCard_lt_of_lt_supportCard`, and `onePath_component_tight_cut_and_loopless`.
- `ThirdIntegralEnumerationBounds.lean`: `weightThreeGraph`, `card_oneThirdEdges_ne_one_of_isThirdIntegral`, `card_crossEdges_le_four_of_disjoint_le_two`, and `pairwise_thirdWeight_le_three_of_disjoint_core_components`.
- `ThirdIntegralBaseCaseZero.lean`: `exists_hamiltonianCycle_four_thirds_of_supportCard_eq`.
