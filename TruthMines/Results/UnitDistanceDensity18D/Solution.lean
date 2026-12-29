module

public import TruthMines.Results.UnitDistanceDensity18D.Statement
import TruthMines.Results.UnitDistanceDensity18D.MainBound

/-!
# Proofs for 18D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity18D

open TruthMines.UnitDistanceDensity18D

/-- Machine-checked proof of `UnitDistanceDensity18DBound69Div12500000`. -/
public theorem unitDistanceDensity18DBound69Div12500000_proved :
    Claim.unitDistanceDensity18DBound69Div12500000_proved :=
  unitDistanceSupremeDensity_le_69_div_12500000

/-- Machine-checked proof of `UnitDistanceAvoiding18DMeasurableSetBound69Div12500000`. -/
public theorem unitDistanceAvoiding18DMeasurableSetBound69Div12500000_proved :
    Claim.unitDistanceAvoiding18DMeasurableSetBound69Div12500000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_69_div_12500000 hA_meas hA_avoid

/-- Machine-checked proof of `MeasurableChromaticNumber18DAtLeast181160`. -/
public theorem measurableChromaticNumber18DAtLeast181160_proved :
    Claim.measurableChromaticNumber18DAtLeast181160_proved :=
  measurableChromaticNumber_ge_181160

end TruthMines.Results.UnitDistanceDensity18D
