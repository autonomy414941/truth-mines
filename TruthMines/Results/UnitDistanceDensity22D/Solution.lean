module

public import TruthMines.Results.UnitDistanceDensity22D.Statement
import TruthMines.Results.UnitDistanceDensity22D.MainBound

/-!
# Proofs for 22D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity22D

open TruthMines.UnitDistanceDensity22D

/-- Machine-checked proof of `UnitDistanceDensity22DBound327Div1000000000`. -/
public theorem unitDistanceDensity22DBound327Div1000000000_proved :
    Claim.unitDistanceDensity22DBound327Div1000000000_proved :=
  unitDistanceSupremeDensity_le_327_div_1000000000

/-- Machine-checked proof of `UnitDistanceAvoiding22DMeasurableSetBound327Div1000000000`. -/
public theorem unitDistanceAvoiding22DMeasurableSetBound327Div1000000000_proved :
    Claim.unitDistanceAvoiding22DMeasurableSetBound327Div1000000000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_327_div_1000000000 hA_meas hA_avoid

/-- Machine-checked proof of `MeasurableChromaticNumber22DAtLeast3058104`. -/
public theorem measurableChromaticNumber22DAtLeast3058104_proved :
    Claim.measurableChromaticNumber22DAtLeast3058104_proved :=
  measurableChromaticNumber_ge_3058104

end TruthMines.Results.UnitDistanceDensity22D
