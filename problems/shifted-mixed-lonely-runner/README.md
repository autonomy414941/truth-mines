# Shifted Mixed Lonely Runner Parameter Spaces (Jensen 2026, Open Question 5)

Status: solved
Branch: shifted-mixed-lonely-runner
PR: tomato414941/truth-mines#619

## Target

Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 27, 2026), Section 5, Open Question 5 (p. 21):
adapting zonotopal covering-radius methods (Henze & Malikiosis 2017; Alcantara, Criado & Santos `arXiv:2506.13379v1`, 2025) to mixed thresholds (`shiftedMixedLonelinessParamSpace k`, `SMLPS_k`) and determining how Questions 2, 3, and 4 transform under arbitrary initial runner positions.

## Verified Results

1. **Mixed-Zonotope Torus-Covering Equivalence & 2D Shift Invariance** (`[Lean]` in `TruthMines/LonelyRunnerMixedThresholds/ShiftedDefs.lean` and `ShiftedZonotope.lean`):
   - `[Lean]` `holdsShiftedMixedLRCOn_mul_left_iff`: positive-dilation invariance `HoldsShiftedMixedLRCOn d (g • s) ↔ HoldsShiftedMixedLRCOn d s` for all `g > 0`.
   - `[Lean]` `exists_unimodularKernelProj_of_gcd_eq_one` and `holdsShiftedMixedLRCOn_iff_mixedZonotope_covers_torus`: every primitive `(n + 1)`-tuple of speeds admits a unimodular integer kernel projection `U : Matrix (Fin n) (Fin (n + 1)) ℤ`, and shifted mixed loneliness at `d ∈ (0, 1/2]^{n+1}` holds iff the mixed `n`-zonotope `Z(U, d)` covers `ℝ^n / ℤ^n`.
   - `[Lean]` `smlps_lt_half`, `smlps_two_eq`, `smlps_two_eq_mlps_two`: `d_i < 1/2` for all `k ≥ 2`, and `SMLPS_2 = MLPS_2 = {d ∈ (0, 1/2]^2 : 2 d_0 + d_1 ≤ 1 ∧ d_0 + 2 d_1 ≤ 1}`.

2. **Reversal of Question 3 at `k = 3` & Strict Shrinkage for `k ≥ 3`** (`[Lean]` in `TruthMines/LonelyRunnerMixedThresholds/ShiftedThreeDim.lean`):
   - `[Lean]` `classical_lrc_three_mem_smlps`, `classical_lrc_three_isShiftedCoordUpperBoundary`, `classical_lrc_three_mem_frontier_smlps`: direct kernel proof of the 4-runner Shifted Lonely Runner Theorem `c_3 = (1/4, 1/4, 1/4) ∈ SMLPS_3` and boundary membership.
   - `[Lean]` `smlps_adj_bound`, `smlps_bridge_bound`, `smlps_three_sum_le_three_fourths`, `smlps_three_sum_eq_iff`, `classical_lrc_three_not_in_convexHull_other_smlps`: proves `6 d_{i_0} + 3 d_{i_1} + 2 d_{i_2} ≤ 3` and `(1 < 3 d_{i_1} + 2 d_{i_2} → 3 d_{i_0} + d_{i_2} ≤ 1)` across all `k ≥ 3`, deduces `d_0 + d_1 + d_2 ≤ 3/4` on `SMLPS_3` with equality iff `d = c_3`, and concludes `c_3 ∉ convexHull ℝ (SMLPS_3 \ {c_3})` (reversing unshifted `MLPS_3`).
   - `[Lean]` `smlps_ssubset_mlps`: `SMLPS_k ⊂ MLPS_k` for every `k ≥ 3`.

3. **Persistence of Question 2 Non-Convexity Across All `k ≥ 3`** (`[Lean]` in `TruthMines/LonelyRunnerMixedThresholds/ShiftedNonConvex.lean`):
   - `[Lean]` `smlps_not_convex`: proves `¬ Convex ℝ (shiftedMixedLonelinessParamSpace k)` for every `k ≥ 3` via `P_1' = (1/3, 1/30, 1/6, 1/(60 k), ...) ∈ SMLPS_k` and `P_2' = (249/1000, 249/1000, 249/1000, 1/(8 * 10^11 * k), ...) ∈ SMLPS_k`, refuting `(1/4) P_1' + (3/4) P_2'` via `smlps_bridge_bound`.
   - `[Lean]` Registered settled `Prop` definitions and `..._proved` theorems in `TruthMines/LonelyRunnerMixedThresholds/Questions.lean` (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only; submission gate `PASS`; Ready PR `#619` opened).

4. **Remaining Open Frontier on `SMLPS_3` Finite Determination**:
   - `[computation]` 2-zonotope torus-covering grid tests show `(0.391, 0.182, 0.05)` passes all permutations of `(1, 2, 3)` and `(1, 2, 4)` in `SMLPS_3` yet fails `(1, 2, 5)`, whereas 120+ boundary-focused trials passing all primitive triples of max speed `≤ 5` (`{1,2,3}, {1,2,4}, {1,2,5}, {1,3,4}, {2,3,5}`) incurred zero exclusions across all primitive triples of max speed `6..10`.
   - `[Lean]` Recorded as open frontier `ShiftedMixedLonelinessThreeFinitelyDetermined` in `TruthMines/LonelyRunnerMixedThresholds/Questions.lean` (statement formalized; truth value open).
