module

public import TruthMines.Results.ArbitraryNormQuadraticKreiss.Defs


/-!
# Norm-Independent Asymptotic Nilpotent Shift Lower Bound (`4 ≤ C_{‖·‖}(E)`)

Proves the universal two-dimensional lower bound `4 ≤ normKreissMultiplier E` across all
finite-dimensional complex normed spaces `E` of dimension at least `2`
(`four_le_normKreissMultiplier_of_two_le_finrank`), specializing the general index-`(m + 1)`
nilpotent rescaling lower bound
`TruthMines.Core.OperatorTheory.Kreiss.normKreissMultiplier_ge_of_finrank_ge` at `m = 1`
(`(1 + 1)^2 / 1^1 = 4`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open TruthMines.Core.OperatorTheory.Kreiss

namespace TruthMines.Results.ArbitraryNormQuadraticKreiss

/-- **Universal arbitrary-norm Kreiss lower bound in dimension `≥ 2`**: on every finite-dimensional
complex normed space `E` with `2 ≤ Module.finrank ℂ E`, `4 ≤ normKreissMultiplier E`. -/
theorem four_le_normKreissMultiplier_of_two_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : 2 ≤ Module.finrank ℂ E) :
    4 ≤ normKreissMultiplier E := by
  have hge := normKreissMultiplier_ge_of_finrank_ge (E := E) (m := 1) le_rfl (by omega)
  norm_num at hge
  exact hge

end TruthMines.Results.ArbitraryNormQuadraticKreiss
