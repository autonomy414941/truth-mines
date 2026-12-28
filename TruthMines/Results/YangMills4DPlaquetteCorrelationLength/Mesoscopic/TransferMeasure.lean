module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.BoundarySchwingerScaling
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.CyclicSpectrum

/-!
# The actual spectral measure of a centered spatial plaquette

The vector used here is the gauge-invariant time-zero Wilson observable
in the physical OS Hilbert space. In particular the zeroth moment is the
variance, with any possible stationary component retained.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open InfiniteTransfer

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

def plaquetteMean (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) : ℝ :=
  ∫ ω, infinitePlaquetteDefect β (timeAxisSiteZ4 0) ω ∂(μ : Measure (InfiniteGaugeConfig N))

/-- The elementary magnetic energy centered by its own expectation. -/
def insertion (β : ℝ) (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) :
    TimeZero.algebra (SUN N) :=
  let f : C(ℂ, ℂ) := ⟨fun z => β * (1 - z) - plaquetteMean β μ, by fun_prop⟩
  ⟨f.comp (normalizedBoundaryPlaquette N).val, TimeZero.comp_mem _ f⟩

private theorem site_zero : timeAxisSiteZ4 0 = 0 := by
  funext j
  simp [timeAxisSiteZ4]

private theorem insertion_apply (ω : InfiniteGaugeConfig N) :
    (insertion β μ).val ω =
      ((infinitePlaquetteDefect β (timeAxisSiteZ4 0) ω - plaquetteMean β μ : ℝ) : ℂ) := by
  change (β : ℂ) * (1 - (normalizedBoundaryPlaquette N).val ω) - (plaquetteMean β μ : ℂ) = _
  rw [normalizedBoundaryPlaquette_apply, site_zero]
  simp [infinitePlaquetteDefect, infinitePlaquetteReTrace]

private theorem insertion_shift (r : ℕ) (ω : InfiniteGaugeConfig N) :
    (insertion β μ).val (translate r ω) =
      ((infinitePlaquetteDefect β (timeAxisSiteZ4 r) ω - plaquetteMean β μ : ℝ) : ℂ) := by
  have hs : timeSite (r : ℤ) 0 = timeAxisSiteZ4 r := by
    funext j
    by_cases hj : j = 0 <;> simp [timeSite, timeAxisSiteZ4, hj]
  rw [insertion_apply, site_zero]
  simp only [infinitePlaquetteDefect, infinitePlaquetteHolonomy, translate, timeSite_shiftSiteZ4, hs]

private theorem center_identity {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hfg : Integrable (fun ω => f ω * g ω) ν) :
    (∫ ω, (f ω - (∫ x, f x ∂ν)) * (g ω - (∫ x, f x ∂ν)) ∂ν) =
      (∫ ω, f ω * g ω ∂ν) - (∫ ω, f ω ∂ν) * ∫ ω, g ω ∂ν := by
  let m := ∫ x, f x ∂ν
  have he : (fun ω => (f ω - m) * (g ω - m)) =
      fun ω => (f ω * g ω - m * g ω) - (f ω - m) * m := by
    funext ω
    ring
  have h₁ : Integrable (fun ω => f ω * g ω - m * g ω) ν := hfg.sub (hg.const_mul m)
  have h₂ : Integrable (fun ω => (f ω - m) * m) ν := (hf.sub (integrable_const m)).mul_const m
  rw [he, integral_sub h₁ h₂,
    integral_sub hfg (hg.const_mul m), integral_const_mul, integral_mul_const,
    integral_sub hf (integrable_const m)]
  simp [m]

/-- Transfer spectrum seen by the centered plaquette. -/
def plaquetteMeasure (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) :
    Measure unitInterval :=
  observableTimeMeasure hμ hβ (TimeZero.toFuture (insertion β μ))

instance (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) :
    IsFiniteMeasure (plaquetteMeasure hμ hβ) := by
  unfold plaquetteMeasure
  infer_instance

/-- For every discrete time, exactly the connected correlator of the
original real Wilson energy. No hypothesis of uniqueness or mixing. -/
theorem plaquette_moment (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) (r : ℕ) :
    (∫ t, t.val ^ r ∂(plaquetteMeasure hμ hβ)) = plaquetteAxialCorrelator β μ r := by
  let f := infinitePlaquetteDefect (N := N) β (timeAxisSiteZ4 0)
  let g := infinitePlaquetteDefect (N := N) β (timeAxisSiteZ4 r)
  have hf : Continuous f := continuous_infinitePlaquetteDefect _ _
  have hg : Continuous g := continuous_infinitePlaquetteDefect _ _
  have he := center_identity (ν := (μ : Measure (InfiniteGaugeConfig N)))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  apply Complex.ofReal_inj.mp
  rw [plaquetteMeasure, wilson_observable_time_moment, plaquetteAxialCorrelator,
    ← he, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  change star ((insertion β μ).val (reflection ω)) * (insertion β μ).val (translate r ω) = _
  dsimp only
  rw [TimeZero.reflection_apply, insertion_shift, insertion_apply, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_mul]
  rfl

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
