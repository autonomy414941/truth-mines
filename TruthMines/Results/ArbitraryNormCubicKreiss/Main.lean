module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TruthMines.Results.ArbitraryNormCubicKreiss.CubicSharpBanach


/-!
# Exact Universal Three-Dimensional Arbitrary-Norm Kreiss Constant (`C(3) = 27 / 4`)

Main entry point for `TruthMines.Results.ArbitraryNormCubicKreiss`, assembling the resolution of the
optimal three-dimensional arbitrary-norm Kreiss matrix constant problem (extending the classical
LeVeque–Trefethen 1984 / Spijker 1991 spectral-norm theory to arbitrary induced norms, following
`TruthMines.Results.ArbitraryNormQuadraticKreiss`) modulo `hCert : BoundedCubicResolventCoverHolds`
(discharged jointly by the `standard`-tier and `heavy`-tier verifiers in
`certificates/three-dim-kreiss-constant/`):

- **`norm_pow_le_twentySeven_div_four_mul_banach_cubic`**: on any complex Banach space `E`, every
  bounded linear operator `A` annihilated by a nonzero polynomial of degree at most `3` with
  `IsKreissBounded A K` (`1 ≤ K`) satisfies `‖A ^ k‖ ≤ (27 / 4) * K` for all `k : ℕ`.
- **`normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three`**: for every
  three-dimensional complex normed space `E`, the operator-norm Kreiss multiplier supremum satisfies
  `normKreissMultiplier E = 27 / 4`, independent of the choice of norm on `ℂ³`.
- **`arbitraryNormKreissConstant_three`**: the universal three-dimensional arbitrary-norm Kreiss
  constant across all norms on `3`-dimensional complex spaces equals
  `arbitraryNormKreissConstant 3 = 27 / 4`.
- **`arbitraryNormKreissConstant_three_lt_spijker`**: strict improvement `27 / 4 < 3e` over the
  `e · N` upper bound at `N = 3` (proved for the spectral norm by Spijker, *BIT* 31, 1991,
  551–555, and extending to arbitrary operator norms via Hahn–Banach scalar resolvent duality).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open TruthMines.Core.OperatorTheory.Kreiss
open TruthMines.Results.ArbitraryNormQuadraticKreiss

namespace TruthMines.Results.ArbitraryNormCubicKreiss

/-- **Exact universal three-dimensional arbitrary-norm Kreiss constant (`C(3) = 27 / 4`)**:
ranging over all three-dimensional complex normed spaces `E : Type`, the universal Kreiss multiplier
supremum `arbitraryNormKreissConstant 3` equals `27 / 4`. -/
theorem arbitraryNormKreissConstant_three
    (hCert : BoundedCubicResolventCoverHolds) :
    arbitraryNormKreissConstant 3 = (27 / 4 : ℝ≥0∞) :=
  arbitraryNormKreissConstant_eq_of_normKreissMultiplier_eq 3 (27 / 4 : ℝ≥0∞) fun _ _ _ _ hdim =>
    normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three hCert hdim

/-- **Strict improvement over the `3e` Spijker bound at `N = 3`** (Spijker's 1991 spectral-norm
`e · N` bound extended to arbitrary operator norms by Hahn–Banach duality):
`arbitraryNormKreissConstant 3 = 27 / 4 < 3e`. -/
theorem arbitraryNormKreissConstant_three_lt_spijker
    (hCert : BoundedCubicResolventCoverHolds) :
    arbitraryNormKreissConstant 3 < ENNReal.ofReal (3 * Real.exp 1) := by
  rw [arbitraryNormKreissConstant_three hCert]
  have h274 : (27 / 4 : ℝ≥0∞) = ENNReal.ofReal (27 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hlt : (27 / 4 : ℝ) < 3 * Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  rw [h274]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt

end TruthMines.Results.ArbitraryNormCubicKreiss
