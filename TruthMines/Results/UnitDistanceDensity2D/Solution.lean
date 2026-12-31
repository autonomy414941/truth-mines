module

public import TruthMines.Results.UnitDistanceDensity2D.Statement
import TruthMines.Results.UnitDistanceDensity2D.MainBound

/-!
# Proofs for Planar Unit-Distance-Avoiding Density and Hadwiger–Nelson
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity2D

open TruthMines.UnitDistanceDensity2D

/-- Machine-checked proof of Falconer's measurable Hadwiger–Nelson density-to-coloring bound. -/
public theorem falconerMeasurableChromaticDensityBound_proved :
    Claim.falconerMeasurableChromaticDensityBound_proved :=
  fun _ C hC_meas hC_avoid hC_cover =>
    TruthMines.Core.Geometry.EuclideanPeriodization.one_le_card_mul_unitDistanceSupremeDensity_of_cover
      (d := 2) C hC_meas hC_avoid hC_cover

/-- Machine-checked proof of the `O(2) ⋉ 𝕋²` congruence + Boolean-cut spectral dual reduction
for `m₁(ℝ²)`. -/
public theorem planarUnitDistanceAmbrusBooleanDualReduction_proved :
    Claim.planarUnitDistanceAmbrusBooleanDualReduction_proved :=
  fun cert h_prof => unitDistanceSupremeDensity_le_of_ambrusBooleanCert cert h_prof

/-- Machine-checked proof of `m₁(ℝ²) ≤ 3044 / 12500`. -/
public theorem unitDistanceDensity2DBound3044Div12500_proved :
    Claim.unitDistanceDensity2DBound3044Div12500_proved :=
  unitDistanceSupremeDensity_le_3044_div_12500

end TruthMines.Results.UnitDistanceDensity2D
