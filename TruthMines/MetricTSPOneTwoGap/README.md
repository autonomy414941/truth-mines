# Subtour-LP Integrality Gap for Symmetric `(1,2)`-TSP (`≤ 56/45 < 5/4`)

Machine-checked Lean 4 proof (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of an unconditional upper bound strictly below the `5 / 4 = 1.25` record on the integrality gap of the Held–Karp Subtour-Elimination LP (`subtourLP`) for symmetric `(1,2)`-TSP across all `n ≥ 3`.

## Headline Theorem

In [`OneTwoTSPIntegralityGap.lean`](OneTwoTSPIntegralityGap.lean):

```lean
theorem exists_hamiltonianCycle_fifty_six_forty_fifths_of_oneTwoMetric {n : ℕ} (hn : 3 ≤ n)
    {c x : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ ((56 : ℝ) / 45) * lpCost c x
```

where `56 / 45 = 1.2444... < 5 / 4 = 1.25`.

## Relationship to Prior Art

- **Qian, Schalekamp, Williamson, and van Zuylen**, *"On the Integrality Gap of the Subtour LP for the 1,2-TSP"*, *Mathematical Programming* 150(1): 131–151, 2015 (preliminary version in LATIN 2012; arXiv:1107.1630): proved the previously best unconditional upper bound of `5 / 4 = 1.25` for the Subtour LP (`SUBT`) on symmetric `(1,2)`-TSP (Theorem 4.4), together with `26 / 21 ≈ 1.2381` in the special regime `OPT(SUBT) < n + 1/2`.
- **Mnich and Mömke**, *"Improved integrality gap upper bounds for traveling salesperson problems with distances one and two"*, *European Journal of Operational Research* 266(2): 436–457, 2018 (arXiv:1312.2502): proved `5 / 4` for a strengthened LP relaxation (`SER+`) and `1.257` for the standard Subtour LP (`SUBT`).
- **Schalekamp, Williamson, and van Zuylen**, *"2-Matchings, the Traveling Salesman Problem, and the Subtour LP: A Proof of the Boyd-Carr Conjecture"*, *Mathematics of Operations Research* 39(2): 403–417, 2014 (arXiv:1107.1628): proved `OPT(2M) / OPT(SUBT) ≤ 10 / 9`.
- **Papadimitriou and Yannakakis**, *"The Traveling Salesman Problem with Distances One and Two"*, *Mathematics of Operations Research* 18(1): 1–11, 1993: `7 / 6`-approximation algorithm for symmetric `(1,2)`-TSP (and `11 / 9` when `OPT(2M) = n` via 2-matching decomposition).
- **Williamson**, *"Analysis of the Held-Karp Heuristic for the Traveling Salesman Problem"*, MIT/LCS/TR-479, 1990: `10 / 9` lower bound on the Subtour-LP integrality gap for symmetric `(1,2)`-TSP.

## Proof Architecture

1. **Universal-vertex reduction (`OneTwoMetricReduction.lean`, `OneTwoRerouting.lean`, `OneTwoTourShortcutting.lean`)**:
   Whenever `lpCost c x ≥ n + 1`, rerouting unit flow of cost-`2` edges through an added universal cost-`1` vertex preserves `subtourLP` feasibility and exact LP cost while shortcutting any Hamiltonian cycle on `Fin (n + 1)` back to `Fin n` without increasing tour cost. Inducting reduces the theorem to `N ≤ lpCost c x < N + 1`.
2. **Balinski half-integrality and support-preserving single-edge `1`-path canonicalization (`FractionalTwoMatching.lean`, `TwoRegularHalfIntegrality.lean`, `CanonicalHalfIntegralF2M.lean`)**:
   Every fractional `2`-matching `y` with `lpCost c y < N + 1` rounds to a half-integral `2`-matching whose fractional edges form pairwise vertex-disjoint odd `1/2`-cycles and whose support contains at most one cost-`2` edge `e*`. Iteratively eliminating every single-edge `1`-path between fractional vertices (both cross-edges and chords) via alternating `±1/2` cycle shifts and penalty-cost re-rounding preserves `suppEdges y' ⊆ suppEdges y` while strictly shrinking `|fracEdges y|`, yielding a canonical half-integral `2`-matching with zero single-edge `1`-paths and still at most one cost-`2` edge `e*`.
3. **Partial-tour and pure-cycle decomposition (`OneEdgeGraphDecomposition.lean`, `OddCycleGreedyMerge.lean`, `PartialTourDecomposition.lean`)**:
   The `1`-edges decompose into pairwise vertex-disjoint maximal `1`-paths of length `≥ 3` (`2 * q = |fracVerts y|`, `3 * q ≤ |V_frac|`) and integer simple cycles. Applying greedy odd-cycle merging (`(A.len + 2) / 3` merges per clean odd cycle; `A.len / 3` if hit by `e*`) yields pairwise vertex-disjoint pure cost-`1` cycles `C : Fin m → PureCycle c` and a cost-`1` path cover `pc_np` of the complement `V_np` with:
   - Case A (`0` cost-`2` edges): `9 * ℓ ≤ |V_np|` and `N ≤ lpCost c x`;
   - Case B (`e*` on an integer cycle or odd `1/2`-cycle): `9 * ℓ ≤ |V_np| + 6` and `N + 1/2 ≤ lpCost c x`;
   - Case C (`e*` on a maximal `1`-path): `9 * ℓ ≤ |V_np| + 9`, `9 ≤ |V_np|`, and `N + 1/2 ≤ lpCost c x`.
4. **Hall matching, functional-graph `11/9` pure-cycle absorption, and caterpillar spine pairing (`CaterpillarPathCover.lean`, `BipartiteDual.lean`, `FunctionalGraphDecomposition.lean`, `OneTwoTSPIntegralityGap.lean`)**:
   For proper pure cycles, the Subtour-LP cut constraints verify Hall's marriage condition on the pure-cycle–to–vertex cost-`1` incidence graph. Decomposing the resulting functional graph into stars, length-`2` paths, and `V_np`-anchored cycles absorbs non-anchored pure cycles at ratio `≤ 11 / 9` and pairs anchored cycles along `pc_np` spines via `catScan` (`P_sp ≤ T + ℓ` and `2 * P_sp ≤ |V_np| + ℓ`), closing all three cases unconditionally at `56 / 45`.

## Modules

- `Basic.lean`: `edgeFinset`, `cutEdges`, `cutSum`, `subtourLP`, `IsMetric`, `lpCost`, `tourCost`.
- `CycleBijection.lean`: Cyclic bijection tours `tourOfEquiv` and `isHamiltonianCycle_tourOfEquiv`.
- `ChainTours.lean`: Open-chain costs and `exists_hamiltonianCycle_of_nodup_list`.
- `ClosedWalkShortcutting.lean`: `openChainEdges` and `exists_hamiltonianCycle_le_closedChainCost`.
- `OneTwoMetricReduction.lean`: `IsOneTwoMetric`, `costTwoSum`, and universal-vertex extension `extCost` / `extWeight`.
- `OneTwoRerouting.lean`: Subtour-LP preservation under universal-vertex flow rerouting (`extWeight_mem_subtourLP_and_lpCost`).
- `OneTwoTourShortcutting.lean`: Tour shortcutting and inductive reduction to `N ≤ lpCost c x < N + 1` (`exists_reduced_oneTwo_subtourLP`).
- `CaterpillarPathCover.lean`: `IsCostOnePath`, `PureCycle`, `PathCover`, `catScan`, and `PathCover.exists_hamiltonianCycle_le`.
- `BipartiteDual.lean`: Hall marriage pure-cycle matching (`exists_pureCycle_matching`), caterpillar spine covering, and star `11/9` merging.
- `FunctionalGraphDecomposition.lean`: Functional-graph decomposition of pure cycles (`decompose_pureCycles_eleven_ninths`).
- `FractionalTwoMatching.lean`: Fractional `2`-matchings (`IsF2M`) and degree-`≥ 3` cycle elimination.
- `TwoRegularHalfIntegrality.lean`: `SimpleCycle`, `2`-regular decomposition, and Balinski half-integrality (`exists_halfIntegral_f2m`).
- `CanonicalHalfIntegralF2M.lean`: Support-preserving single-edge `1`-path elimination (`exists_canonical_halfIntegral_f2m`).
- `OneEdgeGraphDecomposition.lean`: Maximal `1`-path (`len ≥ 3`) and integer-cycle decomposition (`decompose_canonical_oneEdges`).
- `OddCycleGreedyMerge.lean`: Endpoint-set merging and greedy odd-cycle merging (`greedy_path_merge`, `greedy_oddCycle_merge`).
- `PartialTourDecomposition.lean`: Complete Case A/B/C partial-tour & pure-cycle decomposition (`exists_nonpure_and_pureCycles`).
- `OneTwoTSPIntegralityGap.lean`: Headline theorem `exists_hamiltonianCycle_fifty_six_forty_fifths_of_oneTwoMetric`.
