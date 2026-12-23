module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.WilsonPartition

/-!
# Inserting continuous observables in the absolutely summable Wilson expansion

All bounds hold on the original compact gauge configuration space, before any
choice of intertwiners or magnetic indices.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The native Wilson expectation of every continuous complex observable is given by the
absolutely convergent colored numerator, divided by the actual Wilson partition function. -/
theorem weighted_coloring_expansion (β : ℝ) (hβ : 0 < β) (F : C(GaugeConfig 2 L, ℂ)) :
    let t := fun j : Plaquette4D L → ℕ =>
      ∫ U, (coloringValue β j U : ℂ) * F U ∂configHaar 2 L
    HasSum t (∫ U, (boltzmannWeight β U : ℂ) * F U ∂configHaar 2 L) ∧
      Summable (fun j => ‖t j‖) := by
  dsimp only
  obtain ⟨hint, hb⟩ := coloring_integrable_series (L := L) β hβ
  let M (j : Plaquette4D L → ℕ) (U : GaugeConfig 2 L) := (coloringValue β j U : ℂ) * F U
  have hdom (j : Plaquette4D L → ℕ) (U : GaugeConfig 2 L) :
      ‖M j U‖ ≤ ‖coloringValue β j U‖ * ‖F‖ := by
    simp only [M, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm U) (norm_nonneg _)
  have hI (j : Plaquette4D L → ℕ) : Integrable (M j) (configHaar 2 L) :=
    ((hint j).norm.mul_const (‖F‖ : ℝ)).mono' ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
       (hint j).aestronglyMeasurable).mul F.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall (hdom j))
  have hI' : Summable (fun j : Plaquette4D L → ℕ => ∫ U, ‖M j U‖ ∂configHaar 2 L) :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg (fun U => norm_nonneg _)) (fun j => by
      simpa only [integral_mul_const] using integral_mono (hI j).norm
        ((hint j).norm.mul_const (‖F‖ : ℝ)) (hdom j)) (hb.mul_right ‖F‖)
  have hs := hasSum_integral_of_summable_integral_norm hI hI'
  have e (U : GaugeConfig 2 L) : (∑' j, M j U) = (boltzmannWeight β U : ℂ) * F U :=
    ((Complex.ofRealCLM.hasSum (hasSum_coloringValue β hβ U)).mul_right (F U)).tsum_eq
  simp_rw [e] at hs
  exact ⟨hs, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => norm_integral_le_integral_norm _) hI'⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam
