module

public import TruthMines.Results.UnitDistanceDensity8D.Statement
import TruthMines.Results.UnitDistanceDensity8D.MainBound

/-!
# Proofs for 8D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity8D

/-- Machine-checked proof of `m₁(ℝ⁸) ≤ 10149 / 2000000`. -/
public theorem unitDistanceDensity8DBound10149Div2000000_proved :
    Claim.unitDistanceDensity8DBound10149Div2000000_proved :=
  unitDistanceSupremeDensity_le_10149_div_2000000

/-- Machine-checked proof of `upperCubeDensity A ≤ 10149 / 2000000` for measurable
unit-distance-avoiding `A ⊆ ℝ⁸`. -/
public theorem unitDistanceAvoiding8DMeasurableSetBound10149Div2000000_proved :
    Claim.unitDistanceAvoiding8DMeasurableSetBound10149Div2000000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_10149_div_2000000 hA_meas hA_avoid

/-- Machine-checked proof of `χ_m(ℝ⁸) ≥ 198`. -/
public theorem measurableChromaticNumber8DAtLeast198_proved :
    Claim.measurableChromaticNumber8DAtLeast198_proved :=
  measurableChromaticNumber_ge_198

end TruthMines.Results.UnitDistanceDensity8D
