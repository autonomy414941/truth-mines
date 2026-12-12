# Planar Happy Ending Problem (`TruthMines.PlanarHappyEndingProblem`)

Pure-kernel Lean 4 formalization of the **Planar Happy Ending Problem** (Erdős–Szekeres convex polygon conjecture, $\mathrm{ES}(k) = 2^{k-2} + 1$), establishing new unconditional residual lower bounds advancing Schroeder (2026, Section 9), a new closed-form general-$n$ binomial upper bound strictly improving Nassajian Mojarrad & Vlachos (2016, Theorem 1.1) and Schroeder (2026, Proposition 7.4) for all $n \ge 7$, Baek's unrestricted $4$-cap theorem ($M_n(4, n) = \binom{n-1}{2} + 1$), and structural comparisons between contiguous-split and arbitrary deep-below decomposability (`0 sorry`, `0` extra `axiom`, `0 native_decide`).

## Main Advances & Prior-Art Context

- **Unconditional Residual Lower Bound ($D_n \ge 2^{n-2} - n + 1$, $D_8 \ge 57$, $C_8 + D_8 + 2 \ge 121$)**:
  Schroeder (2026, Section 9, p. 20) studies the projective-residual decomposition $\mathrm{ES}(n) \le C_n + D_n + 2$, records $D_8 \ge 50$ unconditionally (via $M_8(6, 6) \ge 50$, giving $C_8 + D_8 + 2 \ge 114$), and notes that the Erdős–Tuza–Valtr (ETV) conjecture implies $D_8 \le 57$ and $C_8 + D_8 + 2 \in [114, 121]$. `residual_lower_bound_all_n` proves unconditionally that `esRangeConfig (n - 2) 2 (n - 4)` avoids residual $n$-junctions for every $n \ge 6$, establishing $D_8 \ge 57$ (`octagon_residual_ge_57`) and $C_8 + D_8 + 2 \ge 121$ (`octagon_combined_ge_121`) unconditionally and collapsing Schroeder's conditional ETV interval $[114, 121]$ to the exact equality $D_8 = 57$, $C_8 + D_8 + 2 = 121$ (`etv_implies_exact_residual_all_n`).
- **Closed-Form General-$n$ Block-Compressed Upper Bound ($n \ge 7$)**:
  Combining two-sided residual row-width profiles (`residual_two_sided_upper_bound`), $\lfloor (n - 4)/3 \rfloor$ pairwise-disjoint $[2] \times [n - 2]$ horizontal block compressions, and Baek's unrestricted $4$-cap theorem (`unrestricted_4cap_upper_bound`) proves unconditionally in pure kernel for every $n \ge 7$:
  $$D_n \le \binom{2n - 6}{n - 4} - \binom{2n - 8}{n - 5} - \left\lfloor \frac{n - 4}{3} \right\rfloor (n - 2),$$
  $$\mathrm{ES}(n) \le \binom{2n - 5}{n - 2} - \binom{2n - 8}{n - 3} + 2 - \left\lfloor \frac{n - 4}{3} \right\rfloor (n - 2),$$
  strictly improving the explicit closed-form binomial formula $\binom{2n-5}{n-2} - \binom{2n-8}{n-3} + 2$ of Nassajian Mojarrad & Vlachos (2016, Theorem 1.1) and Schroeder (2026, Proposition 7.4) by $\lfloor (n - 4)/3 \rfloor (n - 2) \ge 5$ points for every $n \ge 7$. At $n = 7, 8$, this gives pure-kernel bounds $\mathrm{ES}(7) \le 108$ and $\mathrm{ES}(8) \le 402$ without `native_decide` (note that for $n = 7, 8$ specifically, Schroeder 2026 establishes stronger computer-assisted bounds $\mathrm{ES}(7) \le 81$ and $\mathrm{ES}(8) \le 319$ via LRAT and `native_decide` omission trees, while for sufficiently large $n$ asymptotic $2^{n + o(n)}$ bounds of Suk 2017 and Holmsen–Mojarrad–Pach–Tardos 2020 dominate).

## Module Architecture

1. **`PlanarOrientationAndCupCapChains.lean`** — Foundational planar geometry over `ℝ²` and Mathlib's `ConvexIndependent`, signotope quadruple packets, abscissa-separating shears, and cup–cap polygon decomposition.
2. **`ProjectiveRootAndResidualTransfer.lean`** — Determinant-one projective root map (`projective_root_reduction`), eight-case three-chain bridge (`three_chain_bridge`), residual transfer (`erdos_szekeres_le_balanced_add_residual_add_two`), and `heptagon_residual_five_point_transversal`.
3. **`SplitDecomposableAnd4CapExactThresholds.lean`** — Constructive Erdős–Szekeres/ETV block witnesses (`esCapCupBlock`, `esRangeConfig`), exact split-polygon thresholds (`es_split_exact_all_k`), exact thresholds for contiguous abscissa-split decomposability (`IsContiguouslyDecomposable`, `contiguouslyDecomposable_happy_ending_etv`, `contiguouslyDecomposable_happy_ending_exact_all_k`), and small exact thresholds (`es_3_exact`, `es_4_exact`).
4. **`Unrestricted4CapTheorem.lean`** — Pure-kernel proof of Baek's (2022/2025) unrestricted $4$-cap theorem (`unrestricted_4cap_exact`: $M_n(4, n) = \binom{n-1}{2} + 1$ for all $n \ge 4$ over arbitrary `OrderedPlanarConfig N`), the octagon $22$-point residual transversal (`octagon_residual_transversal`: $D_8 \le M_8(6, 7) + 22$), and Baek–Balko (SoCG 2025, §4) arbitrary deep-below decomposability (`IsDeepBelowPartition`, `IsDeepBelowDecomposable`, `hasConvexNGon_of_deepBelow_cup_cap`, and the $5$-point strict separation `nonContiguousDeepBelowConfig_separates`).
5. **`BlockCompressedResidualBounds.lean`** — Two-sided residual row-width profiles (`residual_two_sided_upper_bound`), `erdos_szekeres_mojarrad_vlachos_upper_bound`, and pairwise-disjoint horizontal $4$-cap block compression (`residual_block_compressed_upper_bound`, `erdos_szekeres_block_compressed_upper_bound`).
6. **`FerrersHookCyclesAndHeptagonUpperBound.lean`** — Common-endpoint cup–cap capacities, `FerrersShape` hook bounds, pure-kernel specializations (`erdos_szekeres_7_le_108`, `erdos_szekeres_8_le_402`), and conditional bridges to `81` and `319`.
7. **`ResidualLowerBoundsAndDecomposabilityBarriers.lean`** — Unconditional residual lower bounds (`residual_lower_bound_all_n`, `octagon_residual_ge_57`, `octagon_combined_ge_121`), exact ETV collapse (`etv_implies_exact_residual_all_n`), and `contiguouslyDecomposable_method_barrier`.
8. **`Questions.lean`** — Frontier `@[open_question]` declarations for open problems and settled advances.

## Verification

```bash
lake build TruthMines.PlanarHappyEndingProblem.Questions
python3 -E -B tools/verify_lean.py --compiled TruthMines/PlanarHappyEndingProblem/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers
```
