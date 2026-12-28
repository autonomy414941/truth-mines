module

public import TruthMines.Results.UnitDistanceDensity24D.Statement
import TruthMines.Results.UnitDistanceDensity24D.MainBound

/-!
# Proofs for 24D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity24D

/-- Machine-checked proof of `UnitDistanceDensity24DBound23Div250000000`. -/
public theorem unitDistanceDensity24DBound23Div250000000_proved :
    Claim.unitDistanceDensity24DBound23Div250000000_proved :=
  unitDistanceSupremeDensity_le_23_div_250000000

/-- Machine-checked proof of `UnitDistanceAvoiding24DMeasurableSetBound23Div250000000`. -/
public theorem unitDistanceAvoiding24DMeasurableSetBound23Div250000000_proved :
    Claim.unitDistanceAvoiding24DMeasurableSetBound23Div250000000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_23_div_250000000 hA_meas hA_avoid

/-- Machine-checked proof of `MeasurableChromaticNumber24DAtLeast10869566`. -/
public theorem measurableChromaticNumber24DAtLeast10869566_proved :
    Claim.measurableChromaticNumber24DAtLeast10869566_proved :=
  measurableChromaticNumber_ge_10869566

end TruthMines.Results.UnitDistanceDensity24D
