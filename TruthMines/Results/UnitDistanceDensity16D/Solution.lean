module

public import TruthMines.Results.UnitDistanceDensity16D.Statement
import TruthMines.Results.UnitDistanceDensity16D.MainBound

/-!
# Proofs for 16D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity16D

open TruthMines.UnitDistanceDensity16D

/-- Machine-checked proof of `UnitDistanceDensity16DBound111Div5000000`. -/
public theorem unitDistanceDensity16DBound111Div5000000_proved :
    Claim.unitDistanceDensity16DBound111Div5000000_proved :=
  unitDistanceSupremeDensity_le_111_div_5000000

/-- Machine-checked proof of `UnitDistanceAvoiding16DMeasurableSetBound111Div5000000`. -/
public theorem unitDistanceAvoiding16DMeasurableSetBound111Div5000000_proved :
    Claim.unitDistanceAvoiding16DMeasurableSetBound111Div5000000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_111_div_5000000 hA_meas hA_avoid

/-- Machine-checked proof of `MeasurableChromaticNumber16DAtLeast45046`. -/
public theorem measurableChromaticNumber16DAtLeast45046_proved :
    Claim.measurableChromaticNumber16DAtLeast45046_proved :=
  measurableChromaticNumber_ge_45046

end TruthMines.Results.UnitDistanceDensity16D
