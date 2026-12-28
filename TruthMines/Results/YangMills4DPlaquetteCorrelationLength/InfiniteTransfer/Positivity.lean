module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.LimitLaw
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Physical
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Observables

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
