module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform directions in the plane

A probability measure on the unit circle, with explicit angular
normalization so that complex mean value identities apply directly.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

/-- Push forward uniform angle in radians to the unit circle. -/
def directions : Measure ℂ :=
  (ENNReal.ofReal (2*π))⁻¹ • (volume.restrict (Ioc 0 (2*π))).map (circleMap 0 1)

lemma measurable_direction : Measurable (circleMap 0 1) := by
  apply Continuous.measurable
  unfold circleMap
  fun_prop

instance : IsProbabilityMeasure directions := by
  constructor
  rw [directions, Measure.smul_apply, Measure.map_apply measurable_direction .univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

lemma unit_ae : ∀ᵐ θ ∂directions, ‖θ‖ = 1 := by
  unfold directions
  apply Measure.ae_smul_measure
  exact (ae_map_iff measurable_direction.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).mpr
      (ae_of_all _ fun t => by simp)

lemma angular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {f : ℂ → F} (hf : Measurable f) :
    (∫ θ, f θ ∂directions) = circleAverage f 0 1 := by
  rw [directions, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), integral_map measurable_direction.aemeasurable
      hf.aestronglyMeasurable, circleAverage_def, intervalIntegral.integral_of_le (by positivity)]

lemma angular_scaled {f : ℂ → ℝ} (hf : Measurable f) (s : ℝ) :
    (∫ θ, f (s • θ) ∂directions) = circleAverage f 0 s := by
  rw [angular (by fun_prop), circleAverage_eq_circleAverage_zero_one (f := f) (c := 0) (R := s)]
  simp [Complex.real_smul]

lemma angular_log (a : ℂ) {s : ℝ} (hs : 0 < s) :
    (∫ θ, log ‖a + s • θ‖ ∂directions) = log (max s ‖a‖) := by
  have H := angular_scaled (f := fun z => log ‖z - (-a)‖) (by fun_prop) s
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hs.ne', zero_sub, neg_neg] at H
  simp only [sub_neg_eq_add, add_comm _ a] at H
  rw [H]
  rw [posLog_eq_log_max_one (by positivity), ← log_mul hs.ne' (by positivity),
    mul_max_of_nonneg _ _ hs.le, mul_one, mul_inv_cancel_left₀ hs.ne']

end TruthMines.PlanarSlicing
