import TruthMines.UnitEquilateralTriangleDensity.SpectralFloorChecker

/-!
# High-Frequency Spectral Floor Certificates (`t ∈ [232960 / 1024, 512]`)

Certifies in the Lean 4 kernel (`decide +kernel`) that `H(t) ≥ -15700286` across all `1,029`
dyadic subintervals of `[227.5, 512]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

theorem highBandLower_eq_true :
    checkFreqBand 66 1102 232960 379904 highFreqLowerGrid = true := by
  decide +kernel

theorem highBandUpper_eq_true :
    checkFreqBand 108 1521 379904 524288 highFreqUpperGrid = true := by
  decide +kernel

end TruthMines.UnitEquilateralTriangleDensity
