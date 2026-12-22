module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.LimitLaw
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Observables

/-!
# Both reflection inequalities for genuine infinite-volume Wilson limits

The one-step form is obtained from **link** reflection of the once-translated
observable. Hermiticity of a single discrete transfer would not yield its positivity.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Filter
open scoped Topology
variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- A bounded continuous test that is positive on all sufficiently long even time circles
retains its inequality for every one of the actual weak Wilson limits. -/
theorem limit_test_re_nonneg (hμ : IsEvenTimePeriodicLimit N β μ)
    {G : InfiniteGaugeConfig N → ℂ} (hG : Continuous G) (threshold : ℕ)
    (hfinite : ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] (M : ℕ), L 0 = 2*M →
      threshold ≤ M → 0 ≤ (wilsonExpectationC N L β (fun U => G (periodicLiftConfig U))).re) :
    0 ≤ (∫ ω, G ω ∂(μ : Measure _)).re := by
  obtain ⟨L, M, hpos, heven, hdiv, hlim⟩ := hμ
  let g : BoundedContinuousFunction (InfiniteGaugeConfig N) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨G, hG⟩
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim g
  have hre := (Complex.continuous_re.tendsto _).comp hg
  apply ge_of_tendsto hre
  filter_upwards [(hdiv 0).eventually_ge_atTop (2*threshold)] with k hk
  let : ∀ i, NeZero (L k i) := hpos k
  change 0 ≤ (∫ ω, G ω ∂(wilsonPeriodicProbMeasure N (L k) β : Measure _)).re
  rw [integral_periodic_complex β hG]
  exact hfinite (L k) (M k) (heven k) (by have := heven k; omega)

/-- Site reflection positivity for all continuous gauge-invariant positive-time windows
of the infinite Wilson lattice; no exponential cluster bound or chosen sequence of boxes. -/
theorem limit_site_nonneg (hμ : IsEvenTimePeriodicLimit N β μ) (F : futureObservables (SUN N)) :
    0 ≤ (∫ ω, star (F.val (reflection ω)) * F.val ω ∂(μ : Measure _)).re := by
  obtain ⟨b, hb⟩ := F.property.2
  apply limit_test_re_nonneg hμ ((F.val.continuous.comp continuous_reflection).star.mul F.val.continuous) (b+1)
  intro L _ M heven hlen
  have h := (wilsonExpectationC_siteReflect_pos heven β (F.val.continuous.comp continuous_periodicLiftConfig)
    (site_support_lift heven (by omega) hb)).2
  change 0 ≤ (wilsonExpectationC N L β (fun U =>
    star (F.val (reflection (periodicLiftConfig U))) * F.val (periodicLiftConfig U))).re
  simp_rw [reflection_lift]
  exact h

/-- One positive integer shift has nonnegative reflected form because the link plane
lies between the two site slices; this is the step where ferromagnetism and gauge
invariance enter, through the existing finite-torus link positivity theorem. -/
theorem limit_link_oneStep_nonneg (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)
    (F : futureObservables (SUN N)) :
    0 ≤ (∫ ω, star (F.val (reflection ω)) * F.val (translate 1 ω) ∂(μ : Measure _)).re := by
  obtain ⟨b, hb⟩ := F.property.2
  let G : InfiniteGaugeConfig N → ℂ := fun ω => F.val (translate 1 ω)
  have hc : Continuous G := F.val.continuous.comp (continuous_translate 1)
  have hsupp : DependsOnWindow 1 (b+1 : ℕ) G := by
    simpa only [Nat.cast_add, Nat.cast_one, zero_add] using hb.translate 1
  apply limit_test_re_nonneg hμ ((F.val.continuous.comp continuous_reflection).star.mul hc) (b+2)
  intro L _ M heven hlen
  let H : GaugeConfig N L → ℂ := fun U => G (periodicLiftConfig U)
  have hgauge (g : Site4D L → SUN N) (U : GaugeConfig N L) : H (gaugeTransform g U) = H U := by
    change F.val (translate 1 (periodicLiftConfig (gaugeTransform g U))) = _
    rw [← gauge_lift, translate_gauge, F.property.1]
  have hpos := (wilsonExpectationC_linkReflect_pos heven (by omega) hβ
    (hc.comp continuous_periodicLiftConfig) hgauge
    (link_support_lift heven (by omega) hsupp)).2
  have hd (U : GaugeConfig N L) : H (linkReflectConfig U) = F.val (reflection (periodicLiftConfig U)) := by
    have hl : periodicLiftConfig (linkReflectConfig U) = reflection (translate 1 (periodicLiftConfig U)) := by
      rw [translate_lift, reflection_lift]
      simp only [linkReflectConfig, Int.cast_one]
    change F.val (translate 1 (periodicLiftConfig (linkReflectConfig U))) = _
    rw [hl, translate_reflection, translate_add, neg_add_cancel, translate_zero]
  change 0 ≤ (wilsonExpectationC N L β (fun U => star (H (linkReflectConfig U)) * H U)).re at hpos
  change 0 ≤ (wilsonExpectationC N L β (fun U =>
    star (F.val (reflection (periodicLiftConfig U))) * H U)).re
  simpa only [hd] using hpos

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
