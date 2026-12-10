import TruthMines.UnitEquilateralTriangleDensity.DiscreteSpectralChecker

/-!
# High-Frequency Spectral Floor Certificates (`t ∈ [189952 / 1024, 512]`)

Certifies in the Lean 4 kernel (`decide +kernel`) that `H(t) ≥ -46382200` across all
`914` dyadic subintervals of `[189952 / 1024, 512]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

theorem highBandLower_eq_true :
    checkFreqBand 54 1031 189952 355328 highFreqLowerGrid = true := by
  decide +kernel

theorem highBandUpper_eq_true :
    checkFreqBand 101 1521 355328 524288 highFreqUpperGrid = true := by
  decide +kernel

end TruthMines.UnitEquilateralTriangleDensity
