# Subtour-LP Integrality Gap for Symmetric `(1,2)`-TSP (`≤ 11/9`)

Machine-checked Lean 4 proof (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of an unconditional `11 / 9 ≈ 1.2222` upper bound on the integrality gap of the Held–Karp Subtour-Elimination LP (`subtourLP`) for symmetric `(1,2)`-TSP across all `n ≥ 3`.

## Headline Theorem

In [`OneTwoTSPIntegralityGap.lean`](OneTwoTSPIntegralityGap.lean):

```lean
theorem exists_hamiltonianCycle_eleven_ninths_of_oneTwoMetric {n : ℕ} (hn : 3 ≤ n)
    {c x : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ ((11 : ℝ) / 9) * lpCost c x
```

where `11 / 9 = 1.2222... < 26 / 21 ≈ 1.2381 < 5 / 4 = 1.25`.

## Relationship to Prior Art

- **Qian, Schalekamp, Williamson, and van Zuylen**, *"On the Integrality Gap of the Subtour LP for the 1,2-TSP"*, *Mathematical Programming* 150(1): 131–151, 2015 (preliminary version in LATIN 2012; arXiv:1107.1630): proved the previously best unconditional upper bound of `5 / 4 = 1.25` for the Subtour LP (`SUBT`) on symmetric `(1,2)`-TSP (Theorem 4.4), together with `26 / 21 ≈ 1.2381` in the restricted regime `OPT(SUBT) < n + 1/2` (and for fractionally Hamiltonian `SUBT` vertices), noting in Remark 4.5: *"It appears that in order to decrease the bound to 10/9, or even 11/9, more substantial new ideas are needed, however."*
- **Mnich and Mömke**, *"Improved integrality gap upper bounds for traveling salesperson problems with distances one and two"*, *European Journal of Operational Research* 266(2): 436–457, 2018 (arXiv:1312.2502): proved `26 / 21` asymptotically (`5 / 4` exact) for the strengthened `SER+` relaxation and `1.257` for the standard Subtour LP (`SUBT`).
- **Schalekamp, Williamson, and van Zuylen**, *"2-Matchings, the Traveling Salesman Problem, and the Subtour LP: A Proof of the Boyd-Carr Conjecture"*, *Mathematics of Operations Research* 39(2): 403–417, 2014 (arXiv:1107.1628): proved `OPT(2M) / OPT(SUBT) ≤ 10 / 9`.
- **Papadimitriou and Yannakakis**, *"The Traveling Salesman Problem with Distances One and Two"*, *Mathematics of Operations Research* 18(1): 1–11, 1993: `7 / 6`-approximation algorithm for symmetric `(1,2)`-TSP and `11 / 9` tour bound relative to an integer minimum `2`-matching (`OPT(2M)`). Our theorem achieves the `11 / 9` ratio directly against the fractional Held–Karp Subtour-LP value `lpCost c x` without losing the `10 / 9` fractional-to-integer `2`-matching gap.
- **Williamson**, *"Analysis of the Held-Karp Heuristic for the Traveling Salesman Problem"*, MIT/LCS/TR-479, 1990: `10 / 9` lower bound on the Subtour-LP integrality gap for symmetric `(1,2)`-TSP.

## Proof Architecture

1. **Universal-vertex reduction (`OneTwoMetricReduction.lean`, `OneTwoRerouting.lean`, `OneTwoTourShortcutting.lean`)**:
   Whenever `lpCost c x ≥ n + 1`, rerouting unit flow of cost-`2` edges through an added universal cost-`1` vertex preserves `subtourLP` feasibility and exact LP cost while shortcutting any Hamiltonian cycle on `Fin (n + 1)` back to `Fin n` without increasing tour cost. Inducting reduces the theorem to `N ≤ lpCost c x < N + 1`.
2. **Balinski half-integrality and cost-preserving single-edge `1`-path canonicalization (`FractionalTwoMatching.lean`, `TwoRegularHalfIntegrality.lean`, `CanonicalHalfIntegralF2M.lean`)**:
   Every fractional `2`-matching `y` with `lpCost c y < N + 1` rounds to a half-integral `2`-matching `(y₀, oddCycles₀)` with `lpCost c y₀ ≤ lpCost c x` and at most one cost-`2` edge `es` in `suppEdges y₀` (carrying fractional weight `1 / 2` when present, so `N + 1 / 2 ≤ lpCost c x`). Iteratively eliminating single-edge `1`-paths via parity-selected alternating `±1/2` cycle shifts and penalty-augmented re-rounding preserves **both** `suppEdges y' ⊆ suppEdges y₀` and `lpCost c y' ≤ lpCost c y₀` while strictly shrinking `|fracEdges y|`. This produces either:
   - **Case A (`0` cost-`2` edges)**: all edges in `suppEdges y` have cost `1` and zero single-edge `1`-paths join fractional vertices (`N ≤ lpCost c x`); or
   - **Case B (`1` fractional cost-`2` edge)**: `N + 1 / 2 ≤ lpCost c x`, `es = A.edge i_es` lies on a unique odd `1/2`-cycle `A ∈ oddCycles`, every other edge in `suppEdges y` (including every `1`-edge) has cost `1`, and every remaining single-edge `1`-path avoids `B.oddVerts` and hits `B.evenVerts` on `B = A.rot (A.next i_es)`.
3. **Oriented caterpillar spine bound with endpoint-potential correction (`CaterpillarPathCover.lean`, `BipartiteDual.lean`)**:
   Instead of treating pure-cycle absorption (`catScan`) and `1`-path counts (`|pc_np|`) via decoupled linear bounds (whose LP optimal combination bottoms out at `26 / 21`), `catScan_eighteen_mul_le_of_oriented` proves a unified amortized spine inequality coupled to the anchor-target set `A_pts = f '' anchors`: orienting each spine `P` (`2 ≤ |P|`) to minimize its front correction `endPsi A_pts ∅` yields
   `18 * |pc_P| ≤ 3 * |P| + 12 * |M_P| + 9 + pathWStar A_pts ∅ P`,
   recovering `-6` whenever an endpoint lies in `A_pts` (or `|P| = 2` with neither endpoint in `A_pts`) and up to `-2` from unanchored prefix/suffix structure (`endPsi A_pts ∅ P + endPsi A_pts ∅ P.reverse`).
4. **Anchor-aware two-phase odd-cycle and open-chain merging (`OneEdgeGraphDecomposition.lean`, `OddCycleGreedyMerge.lean`, `PartialTourDecomposition.lean`)**:
   Decomposing `oneEdges y` directly yields pure cost-`1` cycles `C : Fin m → PureCycle c` and initial maximal `1`-paths `pc₀` on `V_np`. Parameterized by `A_pts`, four local graph-rewriting primitives (`freeze_endpoint` / `freeze_closed_pair`, `op_merge_step`, `op_rotate_closed_pair`, and `op_absorb_head_onto`) merge `pc₀` across the opened cost-`1` chain of `A` (`cms_phase1`, tracked under `Phi_chain` with `ActiveShortSafe`, `Δ Phi_chain ≤ +7`) and all remaining odd `1/2`-cycles (`ocms_phase2` + `cms_phase2`, tracked under `E_star`, `Δ E_star ≤ 0` per odd cycle), reaching `U = ∅` with `E_star A_pts pc_np ∅ ≤ |V_np|` in Case A and `≤ |V_np| + 7` in Case B.
5. **Hall matching, functional-graph `11/9` pure-cycle absorption, and global assembly (`FunctionalGraphDecomposition.lean`, `OneTwoTSPIntegralityGap.lean`)**:
   Combining `9 * |pc_rem| ≤ 2 * |S_rem|` on non-anchored pure cycles with the oriented spine sum `18 * |pc_sp| ≤ 3 * |V_np| + 4 * |S_anc| + E_star A_pts pc_np ∅` gives `18 * |pc_all| ≤ 4 * N` in Case A (`tourCost ≤ (22 / 18) * N ≤ (11 / 9) * lpCost`) and `18 * |pc_all| ≤ 4 * N + 7` in Case B (`18 * tourCost ≤ 22 * N + 7 < 22 * (N + 1 / 2) ≤ 22 * lpCost`), establishing `11 / 9` unconditionally for all `n ≥ 3`.

## Modules

- `Basic.lean`: `edgeFinset`, `cutEdges`, `cutSum`, `subtourLP`, `IsMetric`, `lpCost`, `tourCost`.
- `CycleBijection.lean`: Cyclic bijection tours `tourOfEquiv` and `isHamiltonianCycle_tourOfEquiv`.
- `ChainTours.lean`: Open-chain costs and `exists_hamiltonianCycle_of_nodup_list`.
- `ClosedWalkShortcutting.lean`: `openChainEdges` and `exists_hamiltonianCycle_le_closedChainCost`.
- `OneTwoMetricReduction.lean`: `IsOneTwoMetric`, `costTwoSum`, and universal-vertex extension `extCost` / `extWeight`.
- `OneTwoRerouting.lean`: Subtour-LP preservation under universal-vertex flow rerouting (`extWeight_mem_subtourLP_and_lpCost`).
- `OneTwoTourShortcutting.lean`: Tour shortcutting and inductive reduction to `N ≤ lpCost c x < N + 1` (`exists_reduced_oneTwo_subtourLP`).
- `CaterpillarPathCover.lean`: `IsCostOnePath`, `PureCycle`, `PathCover`, `catScan`, `endPsi`, `pathWStar`, and `catScan_eighteen_mul_le_of_oriented`.
- `BipartiteDual.lean`: Hall marriage pure-cycle matching (`exists_pureCycle_matching`), oriented caterpillar spine covering (`exists_oriented_caterpillar_pathCover_of_spine`), and star `11/9` merging.
- `FunctionalGraphDecomposition.lean`: Functional-graph decomposition of pure cycles (`decompose_pureCycles_eleven_ninths`).
- `FractionalTwoMatching.lean`: Fractional `2`-matchings (`IsF2M`) and degree-`≥ 3` cycle elimination.
- `TwoRegularHalfIntegrality.lean`: `SimpleCycle`, `2`-regular decomposition, and Balinski half-integrality (`exists_halfIntegral_f2m`).
- `CanonicalHalfIntegralF2M.lean`: Cost- and support-preserving single-edge `1`-path canonicalization (`exists_costPreserving_canonical_f2m`).
- `OneEdgeGraphDecomposition.lean`: Maximal `1`-path (`len ≥ 2`) and integer-cycle decomposition (`decompose_oneEdges`).
- `OddCycleGreedyMerge.lean`: Endpoint potentials `E_star` / `Phi_chain` and local path-cover transitions (`freeze_endpoint`, `freeze_closed_pair`, `op_merge_step`, `op_rotate_closed_pair`, `op_absorb_head_onto`).
- `PartialTourDecomposition.lean`: Two-phase odd-cycle / open-chain merger (`cms_phase1`, `cms_phase2`, `ocms_phase2`, `exists_pureCycles_and_anchored_onePath_merger`).
- `OneTwoTSPIntegralityGap.lean`: Headline theorem `exists_hamiltonianCycle_eleven_ninths_of_oneTwoMetric`.
