module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.GammaLaw
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.BandTests
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The continuum low-energy counting function

Removing the unit delay converts the Gamma density into a monomial.
The band measure is consequently an eighth power with no undetermined
multiplicative constant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open ProbabilityTheory Set
open scoped ENNReal

/-- Integrated continuum density, including the color multiplicity. -/
def count (N : ℕ) (A : ℝ) := amplitude N * (A ^ 8 / 40320)

private def truncatedDensity (A : ℝ) := (Icc (0 : ℝ) A).indicator (fun x => 1 / 5040 * x ^ 7)

private theorem truncatedDensity_int (A : ℝ) : Integrable (truncatedDensity A) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact (by fun_prop : Continuous (fun x : ℝ => 1 / 5040 * x ^ 7)).continuousOn.integrableOn_compact
    isCompact_Icc

private theorem integral_truncatedDensity {A : ℝ} (hA : 0 ≤ A) :
    (∫ x, truncatedDensity A x) = A ^ 8 / 40320 := by
  rw [truncatedDensity, integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hA, integral_pow]
  norm_num
  ring

private def densityTest (A B x : ℝ) := (gammaPDF 8 1 x).toReal • probe A B (expTime x)

private theorem densityTest_of_nonneg (A B : ℝ) {x : ℝ} (hx : 0 ≤ x) (h : A < B) :
    densityTest A B x = 1 / 5040 * x ^ 7 * ramp A B (Real.exp (-x)) := by
  have hΓ : Real.Gamma 8 = 5040 := by
    convert Real.Gamma_nat_eq_factorial 7 using 1 <;> norm_num [Nat.factorial]
  rw [densityTest, gammaPDF, ENNReal.toReal_ofReal
    (gammaPDFReal_nonneg (by norm_num) (by norm_num) _), gammaPDFReal, ite_eq_left hx,
    Real.one_rpow, hΓ, one_mul, smul_eq_mul, mul_assoc (_ * _)]
  rw [← expTime_val hx, mul_probe h]
  norm_num

private theorem densityTest_bounds {A B : ℝ} (h : A < B) (x : ℝ) :
    truncatedDensity A x ≤ densityTest A B x ∧ densityTest A B x ≤ truncatedDensity B x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [densityTest_of_nonneg A B hx h, truncatedDensity, truncatedDensity]
    have hp : 0 ≤ (1 : ℝ) / 5040 * x ^ 7 := by positivity
    constructor
    · by_cases ha : x ≤ A
      · rw [indicator_of_mem (show x ∈ Icc (0 : ℝ) A from ⟨hx, ha⟩),
          ramp_left h (Real.exp_le_exp.mpr (neg_le_neg ha)), mul_one]
      rw [indicator_of_notMem (show x ∉ Icc (0 : ℝ) A from fun hy => ha hy.2)]
      exact mul_nonneg hp (ramp_nonneg _ _ _)
    · by_cases hb : x ≤ B
      · rw [indicator_of_mem (show x ∈ Icc (0 : ℝ) B from ⟨hx, hb⟩)]
        exact mul_le_of_le_one_right hp (ramp_le_one _ _ _)
      rw [indicator_of_notMem (show x ∉ Icc (0 : ℝ) B from fun hy => hb hy.2),
        ramp_right h (Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge hb))), mul_zero]
  · have hnot (u : ℝ) : x ∉ Icc (0 : ℝ) u := fun hx' => hx.not_ge hx'.1
    simp [truncatedDensity, densityTest, gammaPDF_of_neg hx, hnot]

theorem profile_test (N : ℕ) {A B : ℝ} (hA : 0 ≤ A) (h : A < B) :
    count N A ≤ (∫ t, probe A B t ∂(profile N : Measure unitInterval)) ∧
    (∫ t, probe A B t ∂(profile N : Measure unitInterval)) ≤ count N B := by
  have h0 : 0 ≤ amplitude N := by unfold amplitude; positivity
  have he : (∫ t, probe A B t ∂(profile N : Measure unitInterval)) =
      amplitude N * ∫ x, densityTest A B x := by
    change (∫ t, probe A B t ∂(ENNReal.ofReal (amplitude N) •
      (gammaMeasure 8 1).map expTime)) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal h0, smul_eq_mul,
      integral_map continuous_expTime.measurable.aemeasurable
        (continuous_probe _ _).aestronglyMeasurable, gammaMeasure,
      integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 8 1)
        (measurable_gammaPDFReal 8 1).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  have hi : Integrable (densityTest A B) := by
    have hm : Measurable (densityTest A B) :=
      (measurable_gammaPDFReal 8 1).ennreal_ofReal.ennreal_toReal.smul
        ((continuous_probe A B).comp continuous_expTime).measurable
    refine (truncatedDensity_int B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hx : 0 ≤ truncatedDensity A x :=
      indicator_nonneg (fun x hmem => by
        have hx := hmem.1
        positivity) _
    rw [Real.norm_of_nonneg (hx.trans (densityTest_bounds h x).1)]
    exact (densityTest_bounds h x).2
  rw [he, count, count, ← integral_truncatedDensity hA, ← integral_truncatedDensity (hA.trans h.le)]
  exact ⟨mul_le_mul_of_nonneg_left
    (integral_mono (truncatedDensity_int A) hi (fun x => (densityTest_bounds h x).1)) h0,
    mul_le_mul_of_nonneg_left (integral_mono hi (truncatedDensity_int B)
      (fun x => (densityTest_bounds h x).2)) h0⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
