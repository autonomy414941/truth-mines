module

public import TruthMines.Results.UnitDistanceDensity12D.Statement
import TruthMines.Results.UnitDistanceDensity12D.MainBound

/-!
# Proofs for 12D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity12D

open TruthMines.UnitDistanceDensity12D

/-- Machine-checked proof of `m₁(ℝ¹²) ≤ 1413 / 4000000`. -/
public theorem unitDistanceDensity12DBound1413Div4000000_proved :
    Claim.unitDistanceDensity12DBound1413Div4000000_proved :=
  unitDistanceSupremeDensity_le_1413_div_4000000

/-- Machine-checked proof of `upperCubeDensity A ≤ 1413 / 4000000` for measurable
unit-distance-avoiding `A ⊆ ℝ¹²`. -/
public theorem unitDistanceAvoiding12DMeasurableSetBound1413Div4000000_proved :
    Claim.unitDistanceAvoiding12DMeasurableSetBound1413Div4000000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_1413_div_4000000 hA_meas hA_avoid

/-- Machine-checked proof of `χ_m(ℝ¹²) ≥ 2831`. -/
public theorem measurableChromaticNumber12DAtLeast2831_proved :
    Claim.measurableChromaticNumber12DAtLeast2831_proved :=
  measurableChromaticNumber_ge_2831

end TruthMines.Results.UnitDistanceDensity12D
