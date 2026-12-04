# Transition Exponent for Balanced Repetitions of an Orthonormal Basis

This directory contains a complete, zero-`sorry` Lean 4 formalization of the main theorem and corollaries from `experiments/repeated-frame-minimizers/README.md`, establishing the `p_*^𝔽(d, N) → 2` limit with uniform two-sided `Θ(1 / N)` transition rate and all equality cases for the finite `p`-frame potential over both `ℝ` and `ℂ` (toward Glazyrin–Park Conjecture 5.1 and Ben-Av et al. Conjecture 3.3; as documented in `experiments/repeated-frame-minimizers/sources.md`, quotient-only dependence in Glazyrin–Park Conjecture 5.1 and monotonicity in `N` in Ben-Av et al. Conjecture 3.3 remain open):

> Fix `𝔽 = ℝ` or `ℂ`, `d ≥ 2`, and `N = k d + r` with `0 ≤ r < d`. For `X = (x_i)_{i=1}^N` on the unit sphere of `𝔽^d`, put
> `F_p(X) = ∑_{i,j} |⟪x_i, x_j⟫|^p`, `B = (d - r) k² + r (k + 1)² = N² / d + Δ`, `Δ = r (d - r) / d`.
> 1. If `0 < p < 2` and `(2 - p) N ≥ 32768 d⁴`, then `F_p(X) ≥ B`, with equality if and only if `X` is a balanced repeated orthonormal basis (up to common linear isometry, ordering permutation, and individual unit scalars).
> 2. If `0 < r < d`, `k ≥ r`, `0 < p < 2`, and `(2 - p) N ≤ (d - r) / (4 d (d + 1))`, there exists a real (hence also complex, via `simplex_tight_frame_competitor_over`) unit configuration with `F_p(X) ≤ B - Δ / 2`.
> 3. If `r = 0` and `N ≥ d`, the conclusion of (1) holds for every `0 < p < 2`.
>
> For `N > 16384 d⁴`, let `p_*^𝔽(d, N)` be the supremum of exponents in `(0, 2]` where balanced repeated bases minimize `F_p`. Then `0 < p_*^𝔽(d, N) ≤ 2`, the optimality set is `(0, p_*^𝔽(d, N)]`, balanced repeated bases are the unique minimizers for every `0 < p < p_*^𝔽(d, N)`, `p_*^𝔽(d, N) = 2` whenever `d ∣ N`, `p_*^ℂ(d, N) ≤ p_*^ℝ(d, N)`, and whenever `0 < r < d`:
> `(d - r) / (4 d (d + 1) N) < 2 - p_*^𝔽(d, N) ≤ 32768 d⁴ / N`.

All definitions and proofs are carried out directly over `EuclideanSpace 𝕜 (Fin d)` for `[RCLike 𝕜]` using Mathlib's inner-product space and Hermitian spectral theory, depending only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `native_decide` and no broad `import Mathlib`.

## Proof structure

1. `Defs.lean`: defines `IsUnitConfig`, `sqOverlap`, `framePotential`, `overlapDefect`, `balancedEnergyNat`/`balancedEnergy`, `residueGap`, `canonicalBalancedBasis`, `IsBalancedRepeatedBasis`, explicit symmetry-orbit `IsBalancedBasisOrbit` (proved equivalent via `isBalancedRepeatedBasis_iff_orbit`), `embedRealConfig`, `balancedMinimizes`, `optimalitySet`, `transitionExponent`, and target statements.
2. `IntegerBalancing.lean`: proves integer balancing (`sum_sq_ge_balancedEnergyNat`, `sum_sq_eq_balancedEnergyNat_iff`) via `∑ (c_j - k)(c_j - k - 1) = ∑ c_j² - B` and classifies all zero-defect unit configurations (`zero_defect_energy_ge_balanced_and_eq_iff`).
3. `FrameOperator.lean`: develops rank-1 projectors `projMatrix`, frame operators `frameOp`/`frameOpOn`, Frobenius norm and triangle inequality (`sqrt_frobSq_add_le`), Hermitian rank-1 spectral decomposition (`hermitian_eq_sum_projMatrix`) and quadratic-form bound (`hermitian_abs_quadForm_le_sqrt_frobSq`), centered Frobenius identity and quadratic Welch bound (`frobSq_centered_frameOp`, `welch_bound`), projective sine triangle inequality (`sqrt_one_sub_sqOverlap_triangle`), and off-diagonal quadratic-form bounds for pairwise-low anchors (`linearIndependent_of_pairwise_low`, `sum_sqOverlap_anchors_ge`).
4. `QuadraticRounding.lean`: proves the deterministic rounding inequality `B - F_2 ≤ 8192 d⁴ M / N` (`quadratic_rounding_bound`) for `d ≥ 2`, `N ≥ 8 d²`, via good/bad splitting, exact `d`-anchor clustering (`exists_unique_anchor_clustering`), per-cluster top-eigenvalue rounding (`cluster_rounding_diff_bounds`), and centered trace expansion.
5. `Competitor.lean`: constructs a regular unit simplex in `ℝ^d` (`exists_regular_unit_simplex`), builds the tight competitor combining `k - r` orthonormal bases and `r` simplices, proves `t^p - t^2 ≤ 2 - p` (`rpow_sub_sq_le_two_sub`), and proves both `simplex_tight_frame_competitor` (real) and `simplex_tight_frame_competitor_over` (polymorphic `[RCLike 𝕜]`).
6. `Main.lean`: proves the defect penalty `F_p ≥ F_2 + ((2 - p) / 2) M`, assembles `repeated_basis_optimality_near_two`, `divisible_repeated_basis_optimality`, `transition_exponent_properties`, `complex_le_real_transition`, and `repeated_frame_minimizers_full`.
7. `Questions.lean`: registers the settled `@[open_question]` declaration `RepeatedFrameTransitionRateAndUniqueness` for `#frontier`.

## Verification

Build and audit all seven modules from the repository root:

```bash
lake build TruthMines.RepeatedFrameMinimizers.Questions
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/RepeatedFrameMinimizers/*.lean
python3 -E -B -O experiments/repeated-frame-minimizers/verify.py
```
