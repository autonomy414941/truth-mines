module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeReflectionAction

/-! # Real-valued Wilson expectations under complexification and site reflection -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Embedding a real observable into the complex Wilson law embeds its expectation. -/
theorem wilsonExpectationC_ofReal_eq (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectationC N L β (fun U => (f U : ℂ)) = (wilsonExpectation N L β f : ℂ) := by
  rw [← integral_wilsonMeasure_complex, integral_complex_ofReal, integral_wilsonMeasure]

/-- Site reflection preserves the real Wilson expectation at every rank and real coupling. -/
theorem wilsonExpectation_comp_siteReflect (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (siteReflectConfig U)) =
    wilsonExpectation N L β f := by
  unfold wilsonExpectation
  congr 1
  have h := (measurePreserving_siteReflectConfig N L).integral_comp'
    (fun U => f U * boltzmannWeight β U)
  change (∫ U, f (siteReflectConfig U) * boltzmannWeight β (siteReflectConfig U) ∂configHaar N L) = _ at h
  simpa only [boltzmannWeight, wilsonAction_siteReflectConfig] using h

end TruthMines.Core.MeasureTheory.GaugeTheory
