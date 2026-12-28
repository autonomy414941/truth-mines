module

public import TruthMines.Results.UnitDistanceDensity3D.Statement
import TruthMines.Results.UnitDistanceDensity3D.MainBound

/-!
# Proofs for 3D Unit-Distance-Avoiding Upper Density
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity3D

/-- Machine-checked proof of `m₁(ℝ³) ≤ 185537 / 1250000`. -/
public theorem unitDistanceDensity3DBound185537Div1250000_proved :
    Claim.unitDistanceDensity3DBound185537Div1250000_proved :=
  unitDistanceSupremeDensity_le_185537_div_1250000

/-- Machine-checked proof of `upperCubeDensity A ≤ 14843 / 100000`. -/
public theorem unitDistanceAvoidingMeasurableSetBound14843Div100000_proved :
    Claim.unitDistanceAvoidingMeasurableSetBound14843Div100000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_14843_div_100000 hA_meas hA_avoid

end TruthMines.Results.UnitDistanceDensity3D
