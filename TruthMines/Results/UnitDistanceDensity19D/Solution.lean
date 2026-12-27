module

public import TruthMines.Results.UnitDistanceDensity19D.Statement
import TruthMines.Results.UnitDistanceDensity19D.MainBound

/-!
# Proofs for 19D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity19D

/-- Machine-checked proof of `m₁(ℝ¹⁹) ≤ 349 / 125000000`. -/
public theorem unitDistanceDensity19DBound349Div125000000_proved :
    Claim.unitDistanceDensity19DBound349Div125000000_proved :=
  unitDistanceSupremeDensity_le_349_div_125000000

/-- Machine-checked proof of `upperCubeDensity A ≤ 349 / 125000000` for measurable
unit-distance-avoiding `A ⊆ ℝ¹⁹`. -/
public theorem unitDistanceAvoiding19DMeasurableSetBound349Div125000000_proved :
    Claim.unitDistanceAvoiding19DMeasurableSetBound349Div125000000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_349_div_125000000 hA_meas hA_avoid

/-- Machine-checked proof of `χ_m(ℝ¹⁹) ≥ 358167`. -/
public theorem measurableChromaticNumber19DAtLeast358167_proved :
    Claim.measurableChromaticNumber19DAtLeast358167_proved :=
  measurableChromaticNumber_ge_358167

end TruthMines.Results.UnitDistanceDensity19D
