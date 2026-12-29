module

public import TruthMines.Results.UnitDistanceDensity4D.Statement
import TruthMines.Results.UnitDistanceDensity4D.MainBound

/-!
# Proofs for 4D Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity4D

open TruthMines.UnitDistanceDensity4D

/-- Machine-checked proof of `m₁(ℝ⁴) ≤ 447209 / 5000000`. -/
public theorem unitDistanceDensity4DBound447209Div5000000_proved :
    Claim.unitDistanceDensity4DBound447209Div5000000_proved :=
  unitDistanceSupremeDensity_le_447209_div_5000000

/-- Machine-checked proof of `upperCubeDensity A ≤ 44721 / 500000` for measurable
unit-distance-avoiding `A ⊆ ℝ⁴`. -/
public theorem unitDistanceAvoiding4DMeasurableSetBound44721Div500000_proved :
    Claim.unitDistanceAvoiding4DMeasurableSetBound44721Div500000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_44721_div_500000 hA_meas hA_avoid

/-- Machine-checked proof of `χ_m(ℝ⁴) ≥ 12`. -/
public theorem measurableChromaticNumber4DAtLeast12_proved :
    Claim.measurableChromaticNumber4DAtLeast12_proved :=
  fun _ C hC_meas hC_avoid hC_cover =>
    measurable_unitDistanceAvoiding_cover_12_le C hC_meas hC_avoid hC_cover

end TruthMines.Results.UnitDistanceDensity4D
