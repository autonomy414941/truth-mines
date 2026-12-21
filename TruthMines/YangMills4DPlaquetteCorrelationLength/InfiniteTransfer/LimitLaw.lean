module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Geometry
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The genuine Wilson law and its surviving time symmetries in an even-periodic weak limit

These laws concern the actual probability measures on infinite configurations; no invariance
of a subsequential limit is assumed. The complex normalized Gibbs expectation uses the same
Wilson density and measure as the pre-existing real integral theorem.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Filter
open scoped Topology ENNReal
variable {N : ℕ}

/-- Complex counterpart of the real finite-volume Wilson integral formula. -/
theorem integral_wilsonMeasure_complex {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℝ)
    (F : GaugeConfig N L → ℂ) :
    ∫ U, F U ∂(wilsonMeasure N L β) = wilsonExpectationC N L β F := by
  unfold wilsonMeasure wilsonDensityENN wilsonExpectationC
  have hZ := partitionFunction_pos N L β
  have hd : Continuous (fun U : GaugeConfig N L => boltzmannWeight β U / partitionFunction N L β) :=
    (continuous_boltzmannWeight β).div_const _
  have hn (U : GaugeConfig N L) : 0 ≤ boltzmannWeight β U / partitionFunction N L β :=
    div_nonneg (boltzmannWeight_pos β U).le hZ.le
  have he : AEMeasurable (fun U : GaugeConfig N L =>
      ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β)) (configHaar N L) :=
    (ENNReal.continuous_ofReal.comp hd).aemeasurable
  have hlt : ∀ᵐ U ∂(configHaar N L),
      ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul₀ he hlt]
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  calc
    _ = ∫ U : GaugeConfig N L,
        ((boltzmannWeight β U : ℂ) * F U) / (partitionFunction N L β : ℂ) ∂(configHaar N L) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      change (boltzmannWeight β U / partitionFunction N L β) • F U = _
      rw [Complex.real_smul, Complex.ofReal_div]
      ring
    _ = _ := integral_div _ _

theorem integral_periodic_complex {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℝ)
    {F : InfiniteGaugeConfig N → ℂ} (hF : Continuous F) :
    ∫ ω, F ω ∂(wilsonPeriodicProbMeasure N L β : Measure (InfiniteGaugeConfig N)) =
      wilsonExpectationC N L β (fun U => F (periodicLiftConfig U)) := by
  change ∫ ω, F ω ∂((wilsonMeasure N L β).map periodicLiftConfig) = _
  rw [integral_map continuous_periodicLiftConfig.aemeasurable hF.aestronglyMeasurable,
    integral_wilsonMeasure_complex]

/-- Reflection as an invariance of normalized real expectation, before taking a weak limit. -/
theorem wilsonExpectation_siteReflect {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℝ)
    (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (siteReflectConfig U)) = wilsonExpectation N L β f := by
  unfold wilsonExpectation
  rw [← (measurePreserving_siteReflectConfig N L).integral_comp' (fun U => f U * boltzmannWeight β U)]
  have hpt (U : GaugeConfig N L) : f (siteReflectConfig U) * boltzmannWeight β U =
      f (siteReflectMeasurableEquiv N L U) * boltzmannWeight β (siteReflectMeasurableEquiv N L U) := by
    change f (siteReflectConfig U) * boltzmannWeight β U =
      f (siteReflectConfig U) * boltzmannWeight β (siteReflectConfig U)
    rw [boltzmannWeight, boltzmannWeight, wilsonAction_siteReflectConfig]
  simp_rw [hpt]

/-- Time symmetries of every finite-periodic Wilson expectation survive in each weak limit. -/
theorem limit_preserves_of_periodic_invariance {β : ℝ}
    {μ : ProbabilityMeasure (InfiniteGaugeConfig N)} (hμ : IsEvenTimePeriodicLimit N β μ)
    (σ : InfiniteGaugeConfig N → InfiniteGaugeConfig N) (hσ : Continuous σ)
    (hfinite : ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (f : BoundedContinuousFunction (InfiniteGaugeConfig N) ℝ),
      wilsonExpectation N L β (fun U => f (σ (periodicLiftConfig U))) =
        wilsonExpectation N L β (fun U => f (periodicLiftConfig U))) :
    MeasurePreserving σ (μ : Measure _) μ := by
  refine ⟨hσ.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hσ.aemeasurable f.continuous.aestronglyMeasurable]
  obtain ⟨L, M, hpos, _heven, _hgrows, hlim⟩ := hμ
  let ν (k : ℕ) := @wilsonPeriodicProbMeasure N (L k) (hpos k) β
  let g : BoundedContinuousFunction (InfiniteGaugeConfig N) ℝ := BoundedContinuousFunction.mkOfCompact ⟨f ∘ σ, f.continuous.comp hσ⟩
  have hf := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
  have heq (k : ℕ) : (∫ x, g x ∂(ν k : Measure _)) = ∫ x, f x ∂(ν k : Measure _) := by
    let : ∀ i, NeZero (L k i) := hpos k
    rw [show ν k = wilsonPeriodicProbMeasure N (L k) β from rfl,
      integral_wilsonPeriodicProbMeasure β g.continuous,
      integral_wilsonPeriodicProbMeasure β f.continuous]
    exact hfinite (L k) f
  exact tendsto_nhds_unique (hg.congr' (Filter.Eventually.of_forall heq)) hf

theorem limit_preserves_translate {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (j : ℤ) :
    MeasurePreserving (translation (G := SUN N) j) (μ : Measure _) μ := by
  apply limit_preserves_of_periodic_invariance hμ _ (continuous_translate j)
  intro L _ f
  simp_rw [translate_lift]
  exact wilsonExpectation_timeShiftConfig β (j : ZMod (L 0)) (fun ω => f (periodicLiftConfig ω))

theorem limit_preserves_reflection {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) :
    MeasurePreserving (reflectedEquiv (G := SUN N)) (μ : Measure _) μ := by
  apply limit_preserves_of_periodic_invariance hμ _ continuous_reflection
  intro L _ f
  simp_rw [reflection_lift]
  exact wilsonExpectation_siteReflect β (fun ω => f (periodicLiftConfig ω))

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
