module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.WeakLimit
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.LimitLaw
public import Mathlib.Probability.Distributions.Gamma

/-!
# The continuum spectral profile

At unit positive time the density in rescaled energy E is proportional
to E⁷ exp(−E). Mapping E to exp(−E) keeps the time spectrum compact.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped ENNReal
open ProbabilityTheory Set

/-- Compact time coordinate. Only E ≥ 0 contributes to the Gamma measure. -/
def expTime (E : ℝ) : unitInterval :=
  ⟨Real.exp (-(max E 0)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

theorem continuous_expTime : Continuous expTime := by
  unfold expTime
  fun_prop

theorem expTime_val {E : ℝ} (hE : 0 ≤ E) : (expTime E).val = Real.exp (-E) := by
  simp [expTime, max_eq_left hE]

private theorem gamma_moment (n : ℕ) :
    (∫ E, (expTime E).val ^ n ∂(gammaMeasure 8 1)) = (1 / ((n : ℝ) + 1)) ^ 8 := by
  have hm : Measurable (gammaPDF 8 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let f : ℝ → ℝ := fun x => (1 / Real.Gamma 8) *
    (x ^ ((8 : ℝ) - 1) * Real.exp (-(((n : ℝ) + 1) * x)))
  have he : (fun x => (gammaPDF 8 1 x).toReal • (expTime x).val ^ n) =
      (Ici 0).indicator f := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), gammaPDF, ENNReal.toReal_ofReal
        (gammaPDFReal_nonneg (by norm_num) (by norm_num) _), smul_eq_mul,
        gammaPDFReal, ite_eq_left hx, expTime_val hx, ← Real.exp_nat_mul, Real.one_rpow]
      unfold f
      rw [mul_assoc (_ * _), ← Real.exp_add]
      ring_nf
    · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx), gammaPDF_of_neg (lt_of_not_ge hx)]
      simp
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  unfold f
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity)]
  have hn := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 8)).ne'
  rw [Real.rpow_ofNat]
  field_simp

/-- The limiting finite measure, retaining the full amplitude. -/
def profile (N : ℕ) : FiniteMeasure unitInterval := by
  haveI : IsProbabilityMeasure (gammaMeasure 8 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  haveI : IsFiniteMeasure ((gammaMeasure 8 1).map expTime) := (Measure.isFiniteMeasure_map_iff continuous_expTime.measurable.aemeasurable).2 inferInstance
  refine ⟨ENNReal.ofReal (amplitude N) • (gammaMeasure 8 1).map expTime, ⟨?_⟩⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem profile_moment (N n : ℕ) :
    moment n (profile N) = amplitude N * (1 / ((n : ℝ) + 1)) ^ 8 := by
  change (∫ t : unitInterval, t.val ^ n ∂(ENNReal.ofReal (amplitude N) •
    (gammaMeasure 8 1).map expTime)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by unfold amplitude; positivity), smul_eq_mul,
    integral_map continuous_expTime.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun t : unitInterval => t.val ^ n) _), gamma_moment]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
