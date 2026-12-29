module

public import TruthMines.Results.UnitDistanceDensity6D.Statement
import TruthMines.Results.UnitDistanceDensity6D.MainBound

/-!
# Proofs for 6D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity6D

open TruthMines.UnitDistanceDensity6D

/-- Machine-checked proof of `m₁(ℝ⁶) ≤ 911 / 50000`. -/
public theorem unitDistanceDensity6DBound911Div50000_proved :
    Claim.unitDistanceDensity6DBound911Div50000_proved :=
  unitDistanceSupremeDensity_le_911_div_50000

/-- Machine-checked proof of `upperCubeDensity A ≤ 911 / 50000` for measurable
unit-distance-avoiding `A ⊆ ℝ⁶`. -/
public theorem unitDistanceAvoiding6DMeasurableSetBound911Div50000_proved :
    Claim.unitDistanceAvoiding6DMeasurableSetBound911Div50000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_911_div_50000 hA_meas hA_avoid

/-- Machine-checked proof of `χ_m(ℝ⁶) ≥ 55`. -/
public theorem measurableChromaticNumber6DAtLeast55_proved :
    Claim.measurableChromaticNumber6DAtLeast55_proved :=
  measurableChromaticNumber_ge_55

end TruthMines.Results.UnitDistanceDensity6D
