import TruthMines.UnitEquilateralTriangleDensity.SpectralFloorChecker

/-!
# Low-Frequency Spectral Floor Certificates (`t ∈ [0, 232960 / 1024]`)

Certifies in the Lean 4 kernel (`decide +kernel`) that `H(t) ≥ -15700286` across all `1,028`
dyadic subintervals of `[0, 227.5]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

theorem lowBandLower_eq_true :
    checkFreqBand 0 237 0 81664 lowFreqLowerGrid = true := by
  decide +kernel

theorem lowBandUpper_eq_true :
    checkFreqBand 23 676 81664 232960 lowFreqUpperGrid = true := by
  decide +kernel

end TruthMines.UnitEquilateralTriangleDensity
