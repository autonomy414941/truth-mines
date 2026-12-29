module

public import TruthMines.Results.UnitDistanceDensity14D.Statement
import TruthMines.Results.UnitDistanceDensity14D.MainBound

/-!
# Proofs for 14D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity14D

open TruthMines.UnitDistanceDensity14D

/-- Machine-checked proof of `UnitDistanceDensity14DBound19Div250000`. -/
public theorem unitDistanceDensity14DBound19Div250000_proved :
    Claim.unitDistanceDensity14DBound19Div250000_proved :=
  unitDistanceSupremeDensity_le_19_div_250000

/-- Machine-checked proof of `UnitDistanceAvoiding14DMeasurableSetBound19Div250000`. -/
public theorem unitDistanceAvoiding14DMeasurableSetBound19Div250000_proved :
    Claim.unitDistanceAvoiding14DMeasurableSetBound19Div250000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_19_div_250000 hA_meas hA_avoid

/-- Machine-checked proof of `MeasurableChromaticNumber14DAtLeast13158`. -/
public theorem measurableChromaticNumber14DAtLeast13158_proved :
    Claim.measurableChromaticNumber14DAtLeast13158_proved :=
  measurableChromaticNumber_ge_13158

end TruthMines.Results.UnitDistanceDensity14D
