import TruthMines.UnitEquilateralTriangleDensity.DiscreteSpectralChecker

/-!
# Low-Frequency Spectral Floor Certificates (`t ∈ [0, 189952 / 1024]`)

Certifies in the Lean 4 kernel (`decide +kernel`) that `H(t) ≥ -46382200` across all
`913` dyadic subintervals of `[0, 189952 / 1024]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

theorem lowBandLower_eq_true :
    checkFreqBand 0 124 0 42736 lowFreqLowerGrid = true := by
  decide +kernel

theorem lowBandUpper_eq_true :
    checkFreqBand 12 551 42736 189952 lowFreqUpperGrid = true := by
  decide +kernel

end TruthMines.UnitEquilateralTriangleDensity
