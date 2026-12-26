module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TruthMines.Results.ArbitraryNormQuadraticKreiss.QuadraticSharpBanach


/-!
# Exact Universal Two-Dimensional Arbitrary-Norm Kreiss Constant (`C(2) = 4`)

Main entry point for `TruthMines.Results.ArbitraryNormQuadraticKreiss`, assembling the resolution of the
optimal two-dimensional arbitrary-norm Kreiss matrix constant problem (LeVeque–Trefethen 1984;
Spijker 1991):

- **`norm_pow_le_four_mul_banach_quadratic`**: on any complex Banach space `E`, every bounded linear
  operator `A` annihilated by a nonzero polynomial of degree at most `2` with `IsKreissBounded A K`
  (`1 ≤ K`) satisfies `‖A ^ k‖ ≤ 4 * K` for all `k : ℕ`.
- **`normKreissMultiplier_eq_four_of_finrank_eq_two`**: for every two-dimensional complex normed
  space `E`, the operator-norm Kreiss multiplier supremum satisfies `normKreissMultiplier E = 4`,
  completely independent of the choice of norm on `ℂ²`.
- **`arbitraryNormKreissConstant_two`**: the universal two-dimensional arbitrary-norm Kreiss
  constant across all norms on `2`-dimensional complex spaces is `arbitraryNormKreissConstant 2 = 4`.
- **`arbitraryNormKreissConstant_two_lt_spijker`**: strict improvement `4 < 2e` over Spijker's
  (*BIT* 31, 1991, 551–555) arbitrary-norm upper bound `e · N` at `N = 2`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open TruthMines.Core.OperatorTheory.Kreiss

namespace TruthMines.Results.ArbitraryNormQuadraticKreiss

/-- **Exact universal two-dimensional arbitrary-norm Kreiss constant (`C(2) = 4`)**:
ranging over all two-dimensional complex normed spaces `E : Type`, the universal Kreiss multiplier
supremum `arbitraryNormKreissConstant 2` equals `4`. -/
theorem arbitraryNormKreissConstant_two :
    arbitraryNormKreissConstant 2 = (4 : ℝ≥0∞) :=
  arbitraryNormKreissConstant_eq_of_normKreissMultiplier_eq 2 (4 : ℝ≥0∞) fun _ _ _ _ hdim =>
    normKreissMultiplier_eq_four_of_finrank_eq_two hdim

/-- **Strict improvement over Spijker's 1991 arbitrary-norm bound at `N = 2`**:
`arbitraryNormKreissConstant 2 = 4 < 2e`. -/
theorem arbitraryNormKreissConstant_two_lt_spijker :
    arbitraryNormKreissConstant 2 < ENNReal.ofReal (2 * Real.exp 1) := by
  rw [arbitraryNormKreissConstant_two]
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have hlt : (4 : ℝ) < 2 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [h4]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt

end TruthMines.Results.ArbitraryNormQuadraticKreiss
