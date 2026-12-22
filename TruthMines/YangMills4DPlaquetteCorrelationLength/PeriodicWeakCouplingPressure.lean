module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.SUNLieChartAndHaar

/-!
# Target statement for periodic Wilson weak-coupling pressure

The proposition below uses the actual periodic Wilson partition function
and the canonical `SU(N)` exponential chart. It is a specification, not
a proved theorem.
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

/-- Target: the native four-dimensional periodic `SU(N)` log partition
function per site, including its constant term and an error uniform over
all side lengths at least twice the mesoscopic side. -/
def PeriodicWilsonWeakCouplingPressure (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∃ (c β₀ C : ℝ), 0 < c ∧ Real.exp 1 < β₀ ∧ 0 < C ∧
    IsSUNHaarExponentialDensity (le_trans (by decide) hN) c ∧
    ∀ β : ℝ, β₀ ≤ β →
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)],
        (∀ i, 2 * wilsonPressureBoxScale β ≤ L i) →
        let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
        |Real.log (partitionFunction N L β) / (Fintype.card (Site4D L) : ℝ) +
            (3 * D / 2) * Real.log β -
            (3 * Real.log c + (3 * D / 2) * Real.log (2 * Real.pi * (N : ℝ)) -
              D * maxwellDispersionIntegral4D)| ≤
          C * Real.log β / (wilsonPressureBoxScale β : ℝ)

end TruthMines.YangMills4DPlaquetteCorrelationLength
