module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.WeakLimit

/-!
# Delay and rescale a transfer measure

We evaluate the spectrum at one mesoscopic separation, multiply the
measure by the same transfer factor and rescale by r⁸. No division by
a correlation and no convention at a vanishing denominator are needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped ENNReal

/-- The positive-time spectral coordinate. -/
def timePower (r : ℕ) (x : unitInterval) : unitInterval :=
  ⟨x.val ^ r, pow_nonneg x.property.1 r, pow_le_one₀ x.property.1 x.property.2⟩

theorem continuous_timePower (r : ℕ) : Continuous (timePower r) := by
  unfold timePower
  fun_prop

def weight (r : ℕ) (x : unitInterval) := (r : ℝ) ^ 8 * x.val ^ r

private theorem weight_nonneg (r : ℕ) (x : unitInterval) : 0 ≤ weight r x := by
  have h := x.property.1
  unfold weight
  positivity

private theorem weight_continuous (r : ℕ) : Continuous (weight r) := by
  unfold weight
  fun_prop

def tilt (r : ℕ) (ν : Measure unitInterval) : Measure unitInterval :=
  ν.withDensity (fun x => ENNReal.ofReal (weight r x))

instance (r : ℕ) (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    IsFiniteMeasure (tilt r ν) := by
  have h : Integrable (weight r) ν :=
    (weight_continuous r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold tilt
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall (weight_nonneg r))]
  exact ENNReal.ofReal_ne_top

/-- The pushforward of r⁸ λʳ dν(λ) by the map λ ↦ λʳ. -/
def rescaled (r : ℕ) (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    FiniteMeasure unitInterval :=
  ⟨(tilt r ν).map (timePower r), (Measure.isFiniteMeasure_map_iff
    (continuous_timePower r).measurable.aemeasurable).2 inferInstance⟩

theorem rescaled_integral (r : ℕ) (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {f : unitInterval → ℝ} (hf : Continuous f) :
    (∫ t, f t ∂(rescaled r ν : Measure unitInterval)) =
      (r : ℝ) ^ 8 * ∫ x, x.val ^ r * f (timePower r x) ∂ν := by
  change (∫ t, f t ∂((tilt r ν).map (timePower r))) = _
  rw [integral_map (continuous_timePower r).measurable.aemeasurable hf.aestronglyMeasurable, tilt,
    integral_withDensity_eq_integral_toReal_smul (weight_continuous r).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (weight_nonneg r x), smul_eq_mul, weight, mul_assoc]

theorem rescaled_moment (r n : ℕ) (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    moment n (rescaled r ν) = (r : ℝ) ^ 8 * ∫ x, x.val ^ ((n + 1) * r) ∂ν := by
  rw [moment, rescaled_integral _ _ (by fun_prop)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change x.val ^ r * (x.val ^ r) ^ n = _
  rw [← pow_mul, ← pow_add, Nat.add_mul, one_mul, Nat.mul_comm n r,
    Nat.add_comm r]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
