/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.NumberFieldBsdRegulatorAndPeriods.NumberFieldHeightsAndPeriods
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.ComplexGaugeHaar

/-!
# Comparison with the native complex-place gauge

This connects the existing scalar local period to the Core Haar construction
without adding imports to the standalone scalar period definitions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

namespace TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

/-- The existing number-field scalar complex period is the actual Haar mass
of the absolute invariant differential. -/
theorem complexWeierstrassPeriod_eq_complexGaugeMeasure_univ_toReal
    (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    complexWeierstrassPeriod E = (complexGaugeMeasure E Set.univ).toReal := by
  have hc (z : ℂ) : E.Ψ₂Sq.eval z = weierstrassFourCubic E z := by
    simp [WeierstrassCurve.Ψ₂Sq, weierstrassFourCubic]
  rw [complexGaugeMeasure_univ_toReal, complexWeierstrassPeriod]
  simp_rw [hc, div_eq_mul_inv]
  rw [integral_const_mul]

end TruthMines.Results.NumberFieldBsdRegulatorAndPeriods
