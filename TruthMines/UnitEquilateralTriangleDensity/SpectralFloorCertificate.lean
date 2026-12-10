import TruthMines.UnitEquilateralTriangleDensity.SpectralFloorChecker
import TruthMines.UnitEquilateralTriangleDensity.BesselGridMarchCert
import TruthMines.UnitEquilateralTriangleDensity.LowFrequencySpectralCert
import TruthMines.UnitEquilateralTriangleDensity.HighFrequencySpectralCert

/-!
# Global Spectral Floor Theorem for the 23-Point Coupled Moser-Spindle Probe

Assembles the contractive ODE march certificates (`BesselGridMarchCert`), the low- and
high-frequency dyadic interval certificates (`LowFrequencySpectralCert`,
`HighFrequencySpectralCert`), and the analytic `[512, ∞)` tail bound into the global Bessel
floor `H(t) ≥ -46382200` for all `t > 0`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

theorem spectral_floor_coupledSpindle :
    ∀ t : ℝ, 0 < t →
      (-46382200 : ℝ) ≤
        (coupledSpindleRwList.map fun rw => rw.2 * besselJ0 (rw.1 * t)).sum :=
  spectral_floor_of_march_and_bands
    marchLowRange_eq_true marchMidRange_eq_true marchHighRange_eq_true
    lowBandLower_eq_true lowBandUpper_eq_true
    highBandLower_eq_true highBandUpper_eq_true

end TruthMines.UnitEquilateralTriangleDensity
