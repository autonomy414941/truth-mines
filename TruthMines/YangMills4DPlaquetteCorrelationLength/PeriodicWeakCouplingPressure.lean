module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.SUNLieChartAndHaar

/-!
# Normalizations for periodic Wilson weak-coupling pressure

The local Haar density and the Maxwell dispersion integral used in
`periodic_wilson_weakCoupling_pressure`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Filter Set
open scoped BigOperators

/-- The per-coordinate logarithmic Maxwell dispersion integral, in the
open-box Fourier coordinates. -/
noncomputable def maxwellDispersionIntegral4D : ℝ :=
  ∫ x in Set.Icc (0 : Fin 4 → ℝ) (1 : Fin 4 → ℝ),
    Real.log (4 * ∑ i : Fin 4, Real.sin (Real.pi * x i / 2) ^ 2)

/-- The mesoscopic side length at weak coupling. -/
noncomputable def wilsonPressureBoxScale (β : ℝ) : ℕ :=
  ⌊β ^ ((1 : ℝ) / 24)⌋₊

/-- The normalized one-link Haar density at the identity in the existing
orthonormal exponential coordinates. -/
def IsSUNHaarExponentialDensity {N : ℕ} (hN : 1 ≤ N) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r < r₀ →
      let B : Set (Fin (N ^ 2 - 1) → ℝ) :=
        {x | ∑ i : Fin (N ^ 2 - 1), x i ^ 2 < r ^ 2}
      |(sunHaar N).real (sunExpCoord hN '' B) /
        (volume : Measure (Fin (N ^ 2 - 1) → ℝ)).real B - c| < ε

end TruthMines.YangMills4DPlaquetteCorrelationLength
