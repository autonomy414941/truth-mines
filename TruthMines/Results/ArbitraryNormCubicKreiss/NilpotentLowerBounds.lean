module

public import TruthMines.Results.ArbitraryNormQuadraticKreiss.Defs


/-!
# Norm-Independent Asymptotic Index-3 Nilpotent Shift Lower Bound (`27 / 4 ≤ C_{‖·‖}(E)`)

Proves the universal finite-dimensional lower bound `27 / 4 ≤ normKreissMultiplier E` across all
finite-dimensional complex normed spaces `E` (`[FiniteDimensional ℂ E]`) with
`3 ≤ Module.finrank ℂ E` (`twentySeven_div_four_le_normKreissMultiplier_of_three_le_finrank`),
specializing the general index-`(m + 1)` nilpotent rescaling lower bound
`TruthMines.Core.OperatorTheory.Kreiss.normKreissMultiplier_ge_of_finrank_ge` at `m = 2`
(`(2 + 1)^3 / 2^2 = 27 / 4`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open TruthMines.Core.OperatorTheory.Kreiss

namespace TruthMines.Results.ArbitraryNormCubicKreiss

/-- **Universal arbitrary-norm Kreiss lower bound in dimension `≥ 3`**: on every finite-dimensional
complex normed space `E` with `3 ≤ Module.finrank ℂ E`, `(27 / 4 : ℝ≥0∞) ≤ normKreissMultiplier E`. -/
theorem twentySeven_div_four_le_normKreissMultiplier_of_three_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : 3 ≤ Module.finrank ℂ E) :
    (27 / 4 : ℝ≥0∞) ≤ normKreissMultiplier E := by
  have hge := normKreissMultiplier_ge_of_finrank_ge (E := E) (m := 2) (by omega) (by omega)
  have h274 : ENNReal.ofReal ((((2 : ℕ) : ℝ) + 1) ^ (2 + 1) / ((2 : ℕ) : ℝ) ^ 2) =
      (27 / 4 : ℝ≥0∞) := by
    have h1 : ((((2 : ℕ) : ℝ) + 1) ^ (2 + 1) / ((2 : ℕ) : ℝ) ^ 2) = (27 / 4 : ℝ) := by norm_num
    rw [h1, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rwa [h274] at hge

end TruthMines.Results.ArbitraryNormCubicKreiss
