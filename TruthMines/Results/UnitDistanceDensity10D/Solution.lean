module

public import TruthMines.Results.UnitDistanceDensity10D.Statement
import TruthMines.Results.UnitDistanceDensity10D.MainBound

/-!
# Proofs for 10D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity10D

open TruthMines.UnitDistanceDensity10D

/-- Machine-checked proof of `m₁(ℝ¹⁰) ≤ 527 / 400000`. -/
public theorem unitDistanceDensity10DBound527Div400000_proved :
    Claim.unitDistanceDensity10DBound527Div400000_proved :=
  unitDistanceSupremeDensity_le_527_div_400000

/-- Machine-checked proof of `upperCubeDensity A ≤ 527 / 400000` for measurable
unit-distance-avoiding `A ⊆ ℝ¹⁰`. -/
public theorem unitDistanceAvoiding10DMeasurableSetBound527Div400000_proved :
    Claim.unitDistanceAvoiding10DMeasurableSetBound527Div400000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_527_div_400000 hA_meas hA_avoid

/-- Machine-checked proof of `χ_m(ℝ¹⁰) ≥ 760`. -/
public theorem measurableChromaticNumber10DAtLeast760_proved :
    Claim.measurableChromaticNumber10DAtLeast760_proved :=
  measurableChromaticNumber_ge_760

end TruthMines.Results.UnitDistanceDensity10D
