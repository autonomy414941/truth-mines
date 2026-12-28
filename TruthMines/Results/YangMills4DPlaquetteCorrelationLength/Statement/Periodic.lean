module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice

/-!
# Periodic infinite-volume Wilson definitions and mesoscopic scales

Shared statement vocabulary extracted verbatim from `PeriodicInfiniteVolumeLimit`, `Main`,
`Mesoscopic.SlidingCost`, and `Mesoscopic.Decay`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Filter Topology
open scoped ENNReal

/-- Infinite-volume `SU(N)` lattice gauge field configuration space `ℤ⁴ × Fin 4 → SU(N)`. -/
abbrev InfiniteGaugeConfig (N : ℕ) := LinkField (SUN N)

/-- Oriented `(μ, ν)`-plaquette holonomy anchored at `x ∈ ℤ⁴` on an infinite-volume configuration. -/
def infinitePlaquetteHolonomy {N : ℕ} (ω : InfiniteGaugeConfig N)
    (x : SiteZ4) (μ ν : Fin 4) : SUN N :=
  ω (x, μ) * ω (shiftSiteZ4 x μ, ν) * (ω (shiftSiteZ4 x ν, μ))⁻¹ * (ω (x, ν))⁻¹

/-- Elementary `(1, 2)`-plane plaquette action density observable
`B_x(ω) = β * (1 - (1 / N) Re Tr U_{x, 12}(ω))` on `InfiniteGaugeConfig N`. -/
noncomputable def infinitePlaquetteDefect {N : ℕ} (β : ℝ) (x : SiteZ4)
    (ω : InfiniteGaugeConfig N) : ℝ :=
  β * (1 - ((infinitePlaquetteHolonomy ω x 1 2).1.trace.re) / (N : ℝ))

/-- Canonical quotient projection `ℤ⁴ → ∏_ν (ℤ / L_ν ℤ)`. -/
def periodicLiftSite (L : Fin 4 → ℕ) (x : SiteZ4) : Site4D L :=
  fun ν => (x ν : ZMod (L ν))

/-- Periodic extension of a finite-torus configuration `U : GaugeConfig N L` to `ℤ⁴`. -/
def periodicLiftConfig {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    InfiniteGaugeConfig N :=
  fun e => U (periodicLiftSite L e.1, e.2)

theorem continuous_periodicLiftConfig {N : ℕ} {L : Fin 4 → ℕ} :
    Continuous (periodicLiftConfig (N := N) (L := L)) :=
  continuous_pi fun e => continuous_apply (periodicLiftSite L e.1, e.2)

/-- Periodic finite-torus 4D `SU(N)` Wilson Gibbs law pushed forward to
`ProbabilityMeasure (InfiniteGaugeConfig N)`. -/
noncomputable def wilsonPeriodicProbMeasure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) : ProbabilityMeasure (InfiniteGaugeConfig N) :=
  ⟨(wilsonMeasure N L β).map periodicLiftConfig,
    ⟨by rw [Measure.map_apply continuous_periodicLiftConfig.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- **Even-Time Periodic Infinite-Volume `SU(N)` Wilson Limit**:
A Borel probability measure `μ` on `InfiniteGaugeConfig N` is an even-time periodic infinite-volume
limit at inverse coupling `β` if it is the weak limit of `wilsonPeriodicProbMeasure N (L k) β`
along a sequence of 4D periodic tori `L k` with even temporal extent `L k 0 = 2 * M k` (and no
spatial parity restriction on `L k 1, L k 2, L k 3`) satisfying `L k ν → ∞` in all 4 directions. -/
def IsEvenTimePeriodicLimit (N : ℕ) (β : ℝ)
    (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) : Prop :=
  ∃ (L : ℕ → Fin 4 → ℕ) (M : ℕ → ℕ) (hpos : ∀ k ν, NeZero (L k ν)),
    (∀ k, L k 0 = 2 * M k) ∧
    (∀ ν : Fin 4, Tendsto (fun k => L k ν) atTop atTop) ∧
    Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 μ)

/-- Infinite-volume connected axial plaquette two-point correlation function
`C_μ(r) = Cov_μ(B_0, B_{r e_0})` along the Euclidean time axis `(r, 0, 0, 0)`. -/
noncomputable def plaquetteAxialCorrelator {N : ℕ} (β : ℝ)
    (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (r : ℕ) : ℝ :=
  (∫ ω, infinitePlaquetteDefect β (timeAxisSiteZ4 0) ω *
      infinitePlaquetteDefect β (timeAxisSiteZ4 r) ω ∂(μ : Measure (InfiniteGaugeConfig N))) -
    (∫ ω, infinitePlaquetteDefect β (timeAxisSiteZ4 0) ω ∂(μ : Measure (InfiniteGaugeConfig N))) *
      (∫ ω, infinitePlaquetteDefect β (timeAxisSiteZ4 r) ω ∂(μ : Measure (InfiniteGaugeConfig N)))

/-- Extended-nonnegative-real axial correlation length `ξ_μ ∈ [0, ∞]` associated to the
monotone-ratio limit `r_edge ∈ (0, 1]` of an axial correlator, defined as the extended-real
reciprocal `(ENNReal.ofReal (-log r_edge))⁻¹ : ℝ≥0∞` of the asymptotic exponential decay rate
`M_μ = -log r_edge`. Under the standard `ℝ≥0∞` convention `(0 : ℝ≥0∞)⁻¹ = ⊤`, a vanishing
exponential decay rate (`r_edge = 1`) corresponds to infinite correlation length
`axialCorrelationLengthENN 1 = ⊤`. -/
noncomputable def axialCorrelationLengthENN (r_edge : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (-Real.log r_edge))⁻¹

namespace Mesoscopic

/-- The natural error in the energy and connected two-point comparisons. -/
noncomputable def rate (β : ℝ) : ℝ := Real.log β / β ^ ((1 : ℝ) / 48)

/-- Upper-bound scale for the inverse correlation length in lattice units. -/
noncomputable def inverseScale (β : ℝ) := rate β ^ ((2 : ℝ) / 15)

/-- Quantitative lower bound at every separation and time-asymptotic
rate for the same remainder. The time plateau is at most B⁸. -/
def DecayBound {N : ℕ} (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) (c B : ℝ) : Prop :=
  ∃ a M : ℝ, 0 ≤ a ∧ a ≤ B ^ 8 ∧ Tendsto (plaquetteAxialCorrelator β μ) atTop (𝓝 a) ∧
    (∀ n, a < plaquetteAxialCorrelator β μ n) ∧
    (∀ n : ℕ, c * Real.exp (-(n : ℝ) * B) ≤
      ((n : ℝ) + 1) ^ 8 * (plaquetteAxialCorrelator β μ n - a)) ∧
    0 ≤ M ∧ M ≤ B ∧
    Tendsto (fun n : ℕ => -Real.log (plaquetteAxialCorrelator β μ n - a) / n) atTop (𝓝 M)

end Mesoscopic

end TruthMines.YangMills4DPlaquetteCorrelationLength
