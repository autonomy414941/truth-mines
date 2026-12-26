module

public import TruthMines.Results.UnitDistanceDensity23D.Statement
import TruthMines.Results.UnitDistanceDensity23D.MainBound

/-!
# Proofs for 23D Unit-Distance-Avoiding Density and Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity23D

open TruthMines.UnitDistanceDensity23D

/-- **Unconditional `17 / 100000000 = 0.00000017` Upper Bound on `m₁(ℝ²³)`**. -/
public theorem unitDistanceDensity23DBound17Div100000000 :
    Claim.unitDistanceDensity23DBound17Div100000000 :=
  unitDistanceSupremeDensity_le_17_div_100000000

/-- **Centered-Cube Upper Density Bound `17 / 100000000 = 0.00000017` in `ℝ²³`**. -/
public theorem unitDistanceAvoiding23DMeasurableSetBound17Div100000000 :
    Claim.unitDistanceAvoiding23DMeasurableSetBound17Div100000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_17_div_100000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²³) ≥ 5882353`**. -/
public theorem measurableChromaticNumber23DAtLeast5882353 :
    Claim.measurableChromaticNumber23DAtLeast5882353 :=
  measurableChromaticNumber_ge_5882353

end TruthMines.Results.UnitDistanceDensity23D
