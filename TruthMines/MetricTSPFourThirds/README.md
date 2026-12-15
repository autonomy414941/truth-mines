# Metric TSP `4/3` Conjecture (`TruthMines.MetricTSPFourThirds`)

## Problem Statement and Canonical External Model

The **Metric TSP `4/3` Conjecture** (Tao's Optimization Problems [`75a`](https://github.com/teorth/optimizationproblems/blob/main/constants/75a.md); Palomar challenge [`PALOMAR-2026-09-26-000005`](https://github.com/troyjlee/tcs-formalizations), `DOI: 10.5281/zenodo.23341600`) asks whether the worst-case integrality gap $C_{75}$ of the Dantzig–Fulkerson–Johnson / Held–Karp subtour-elimination linear program (`SEP(n)`) over all symmetric metrics $c$ on $n \ge 3$ vertices equals $4/3$.

In `Basic.lean`, `subtourLP n`, `IsMetric c`, `lpCost c x`, and `tourCost c w` match the canonical Mathlib-based specification of `Palomar/TSPGap/Challenge.lean`:
- `edgeFinset n`: all $\binom{n}{2}$ off-diagonal unordered pairs `s(u, v) : Sym2 (Fin n)` (`u ≠ v`).
- `subtourLP n`: nonnegativity `0 ≤ x e` on `edgeFinset n`, degree `cutSum x {v} = 2` at every `v : Fin n`, and subtour-elimination `2 ≤ cutSum x S` across every nonempty proper subset `S ⊂ Fin n`.
- `IsMetric c`: nonnegativity `0 ≤ c e` and triangle inequality `c s(u, w) ≤ c s(u, v) + c s(v, w)`.
- Hamiltonian tours: `(w : (⊤ : SimpleGraph (Fin n)).Walk v v)` satisfying `w.IsHamiltonianCycle`.

## Headline Results

### 1. Exact Closed-Form Integrality-Gap Profile for Arbitrary Unequal Spoke Vectors on $\mathcal{F}_3(n)$

By Villa, Vercesi, Barta, and Mastrolilli (*IPCO 2026*, `arXiv:2507.07003`; Optimization Online Aug 2026) and Cook, Hougardy, and Petrich (`arXiv:2603.12995`), every vertex of the subtour polytope $P_{\mathrm{SEP}}^n$ with $n + 3$ nonzero edges belongs to the family $\mathcal{F}_3(n)$ of subdivided triangular prisms $G(L_0, L_1, L_2)$ ($n = L_0 + L_1 + L_2 + 3 \ge 6$, spoke weights $1$, top/bottom triangle rim weights $1/2$). Under the **Few Edges Hypothesis**, $\mathcal{F}_3(n)$ attains the maximum integrality gap across $P_{\mathrm{SEP}}^n$ for every $n \ge 6$. While *Exact subtour ratios for subdivided prisms and Möbius ladders* (`10.5281/zenodo.24569355`, Nov 2026, p. 4) established the equal-length ratio $(2L + 2)/(3L/2 + 2)$ and explicitly noted *"The exact profile for a prescribed unequal-length vector remains open here"*, we resolve the complete unequal-length profile (`exact_subtour_gap_profile_prism3` in `TriangularPrismLowerBound.lean`):

For **every** triple $(L_0, L_1, L_2) \in \mathbb{N}_{\ge 1}^3$ ($n = L_0 + L_1 + L_2 + 3$):
1. **Subtour-LP Feasibility (`prism3Point_mem_subtourLP`)**: `prism3Point L₀ L₁ L₂ ∈ subtourLP n`.
2. **Universal Metric Tour Upper Bound (`exists_hamiltonianCycle_le_prism3GapRatio`)**: via an explicit convex combination of $(L_0 + 2) + (L_1 + 2) + (L_2 + 2)$ shortcutted Hamiltonian cycles (`Walk A_k` and `Walk D_k(t)`), for every metric `IsMetric c` there exists a Hamiltonian cycle `w` satisfying
   $$\mathrm{tourCost}(c, w) \le \frac{4 + 2\left(\frac{1}{L_0} + \frac{1}{L_1} + \frac{1}{L_2}\right)}{3 + 2\left(\frac{1}{L_0} + \frac{1}{L_1} + \frac{1}{L_2}\right)} \cdot \mathrm{lpCost}(c, x_{L_0, L_1, L_2}) < \frac{4}{3}.$$
3. **Matching LP-Optimal Metric Lower Bound (`lpCost_prism3Metric_le_of_mem_subtourLP`, `prism3GapRatio_mul_lpCost_le_tourCost`)**: under the shortest-path metric `c₀ = prism3Metric L₀ L₁ L₂` (`isMetric_prism3Metric`), `prism3Point L₀ L₁ L₂` is an **optimal subtour-LP solution** (`lpCost = 3 + 2(1/L₀ + 1/L₁ + 1/L₂)`), and **every** Hamiltonian cycle has cost at least `4 + 2(1/L₀ + 1/L₁ + 1/L₂)`.

### 2. Strict Unique Balanced Extremizer Across $\mathcal{F}_3(N)$

In `TriangularPrismExtremizer.lean` (`prism3GapRatio_le_balanced`, `prism3GapRatio_eq_balanced_iff`, `prism3GapRatio_lt_four_thirds`), we prove via a discrete secant-line identity that for every vertex count $N \ge 6$ and every $(L_0, L_1, L_2) \in \mathbb{N}_{\ge 1}^3$ with $L_0 + L_1 + L_2 + 3 = N$:
$$\mathrm{prism3GapRatio}(L_0, L_1, L_2) \le \mathrm{prism3GapRatio}\!\left(\left\lfloor \frac{N - 3}{3} \right\rfloor, \left\lfloor \frac{N - 2}{3} \right\rfloor, \left\lfloor \frac{N - 1}{3} \right\rfloor\right) < \frac{4}{3},$$
with equality **if and only if** $[L_0, L_1, L_2]$ is a permutation of $\big[\lfloor (N - 3)/3 \rfloor, \lfloor (N - 2)/3 \rfloor, \lfloor (N - 1)/3 \rfloor\big]$.

### 3. Uniform `9`-Eulerian `4/3`-Domination for Third-Integral Subtour-LP Solutions up to `n + 7` Edges

Fischetti (*A proof of uniform 9-Eulerian 4/3-domination for third-integral ($\le n+6$) and compact 3-Eulerian certification for half-integral ($\le n+10$) TSP solutions*, `10.5281/zenodo.24960562`, Dec 2026, Section 6 Conjecture 8(ii)) proved uniform `9`-Eulerian `4/3`-domination for third-integral points $x \in P_{\mathrm{SEP}}^n \cap \{0, \frac{1}{3}, \frac{2}{3}, 1\}^E$ up to $|\mathrm{supp}(x)| \le n + 6$ (`508` cores) and posed excess $k \ge 7$ as an open conjecture. We resolve $k = 7$ (`|\mathrm{supp}(x)| \le n + 7` for all $n \ge 3$):
- **Lean 4 Structural & Metric Reduction (`ClosedWalkShortcutting.lean`, `ThirdIntegralCoreReduction.lean`)**: proves metric closed-walk shortcutting (`exists_hamiltonianCycle_le_closedChainCost`), uniform `9`-closed-walk `4/3`-domination (`exists_hamiltonianCycle_four_thirds_of_nine_closedWalks`), scaled `6`-regularity and `6`-edge-connectivity on `subtourLP n`, the `7`-state vertex degree profile (`thirdIntegral_vertex_profile`), impossibility of excess $k = 1$ for all $n \ge 3$ (`supportCard_ne_add_one_of_isThirdIntegral`), and the exact `1`-path parity re-insertion and `9`-Eulerian load criterion (`onePath_reinsertion_parity_and_load`).
- **Dual-Enumerated Finite Core Certificate (`certificates/metric-tsp-four-thirds/`)**: independently enumerates via two distinct algorithms and certifies all `4,457` non-isomorphic third-integral cores across $2 \le k \le 7$ (`3,949` cores and `219,093` active split assignments at $k = 7$; `234,995` active split assignments and `4,887` uniform `9`-Eulerian covers cumulative across $2 \le k \le 7$) in exact `int` / `Fraction` arithmetic.

## Module Structure

- `Basic.lean`: `edgeFinset`, `cutEdges`, `cutSum`, `subtourLP`, `IsMetric`, `lpCost`, `tourCost`, `lpCost_ge_of_dualPotentials`, `exists_tour_le_of_weighted_family`.
- `CycleBijection.lean`: bijection between `Equiv.Perm (Fin n)` cyclic listings (`tourOfEquiv`) and `SimpleGraph.Walk.IsHamiltonianCycle` (`exists_equiv_of_isHamiltonianCycle`).
- `ChainTours.lean`: open-chain edge cost `chainCost`, triangle-inequality telescoping, and `exists_hamiltonianCycle_of_nodup_list`.
- `CycleCutParity.lean`: cyclic-tour cut-crossing parity (`even_card_cycCutSteps`), connectivity lower bound (`two_le_card_cycCutSteps`), and finite-slot indicator sums.
- `SubdividedTriangularPrisms.lean`: `prism3Vertices`, `prism3Node`, `prism3Point`, `prism3GapRatio`, and `lpCost_prism3Point`.
- `TriangularPrismSubtourLP.lean`: `prism3Point_mem_subtourLP`.
- `TriangularPrismUpperBound.lean`: `exists_walkA_pair`, `exists_walkD`, and `exists_hamiltonianCycle_le_prism3GapRatio`.
- `TriangularPrismExtremizer.lean`: `prism3GapRatio_lt_four_thirds`, `prism3GapRatio_le_balanced`, and `prism3GapRatio_eq_balanced_iff`.
- `TriangularPrismMetric.lean`: `prism3Metric`, `isMetric_prism3Metric`, `lpCost_prism3Metric_prism3Point`, and `lpCost_prism3Metric_le_of_mem_subtourLP`.
- `TriangularPrismLowerBound.lean`: `four_add_two_inv_le_tourCost_prism3Metric`, `prism3GapRatio_mul_lpCost_le_tourCost`, and `exact_subtour_gap_profile_prism3`.
- `ClosedWalkShortcutting.lean`: `closedChainCost`, `closedChainEdgeCount`, `exists_hamiltonianCycle_le_closedChainCost`, and `exists_hamiltonianCycle_four_thirds_of_nine_closedWalks`.
- `ThirdIntegralCoreReduction.lean`: `IsThirdIntegral`, `thirdWeight`, `thirdIntegral_vertex_profile`, `supportCard_ne_add_one_of_isThirdIntegral`, and `onePath_reinsertion_parity_and_load`.
