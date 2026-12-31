module

public import TruthMines.Core.Probability.Martingale.QuadraticVariation
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Characteristic-function Taylor estimates for martingale increments

A uniform third-order estimate for the imaginary exponential and the
one-step conditional characteristic comparison. The bounded adapted
phase is allowed to depend on the entire past.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

/-- Real formula for Mathlib's native bounded characteristic function. -/
theorem innerProbChar_real_apply (u x : ℝ) :
    BoundedContinuousFunction.innerProbChar u x = Complex.exp ((u*x : ℝ) * Complex.I) := by
  rw [BoundedContinuousFunction.innerProbChar_apply]
  simp [mul_comm]

theorem norm_characteristicPhase (u x : ℝ) : ‖BoundedContinuousFunction.innerProbChar u x‖ = 1 := by
  simp [innerProbChar_real_apply, Complex.norm_exp]

theorem characteristicPhase_add (u x y : ℝ) :
    BoundedContinuousFunction.innerProbChar u (x+y) =
      BoundedContinuousFunction.innerProbChar u x * BoundedContinuousFunction.innerProbChar u y := by
  simp_rw [innerProbChar_real_apply]
  push_cast
  rw [mul_add, add_mul, Complex.exp_add]

/-- A global cubic remainder bound for the characteristic exponential
on the imaginary axis (no exponential moment hypothesis). -/
theorem characteristicPhase_taylor (u x : ℝ) :
    ‖BoundedContinuousFunction.innerProbChar u x - (1 + (u*x : ℝ) * Complex.I - ((u*x)^2/2 : ℝ))‖ ≤
      (Real.exp 1 + 4) * |u*x|^3 := by
  let z : ℂ := (u*x : ℝ) * Complex.I
  let r : ℝ := |u*x|
  have hz : ‖z‖ = r := by simp [z, r, Real.norm_eq_abs]
  have hz2 : z^2 = -(((u*x)^2 : ℝ) : ℂ) := by
    dsimp only [z]
    push_cast
    rw [mul_pow, Complex.I_sq, mul_neg, mul_one]
  have he : (∑ m ∈ Finset.range 3, z^m / (m.factorial : ℂ)) =
      1 + z - ((u*x)^2/2 : ℝ) := by
    norm_num [Finset.sum_range_succ, hz2]
    ring
  rw [innerProbChar_real_apply]
  change ‖Complex.exp z - (1 + z - ((u*x)^2/2 : ℝ))‖ ≤ (Real.exp 1+4)*r^3
  by_cases hr : r ≤ 1
  · rw [← he]
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    rw [hz] at h
    exact h.trans (calc
      _ ≤ r^3 * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (by dsimp [r]; positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ r^3 by dsimp [r]; positivity])
  · have hr1 : 1 ≤ r := le_of_lt (lt_of_not_ge hr)
    have hnorm : ‖Complex.exp z‖ = 1 := by simpa only [innerProbChar_real_apply] using norm_characteristicPhase u x
    have hnorm2 : ‖(((u*x)^2/2 : ℝ) : ℂ)‖ = r^2/2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs]
    have ht := norm_sub_le (Complex.exp z) (1 + z - (((u*x)^2/2 : ℝ) : ℂ))
    have ht2 := norm_sub_le (1 + z) (((u*x)^2/2 : ℝ) : ℂ)
    have ht3 := norm_add_le (1 : ℂ) z
    rw [hnorm] at ht
    rw [hnorm2] at ht2
    rw [norm_one, hz] at ht3
    have hr2 : r ≤ r^2 := by nlinarith
    have hr3 : r^2 ≤ r^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg r)]
    have hr4 : 1 ≤ r^3 := by linarith
    have h := mul_nonneg (Real.exp_pos 1).le (show 0 ≤ r^3 by positivity)
    nlinarith

/-- The same characteristic remainder also has a global quadratic
bound, allowing deterministic-clock partitions with only L² moments. -/
theorem characteristicPhase_taylor_quadratic (u x : ℝ) :
    ‖BoundedContinuousFunction.innerProbChar u x - (1 + (u*x : ℝ) * Complex.I - ((u*x)^2/2 : ℝ))‖ ≤
      (Real.exp 1 + 4) * |u*x|^2 := by
  let r : ℝ := |u*x|
  have hr0 : 0 ≤ r := abs_nonneg _
  by_cases hr : r ≤ 1
  · exact (characteristicPhase_taylor u x).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr)]) (by positivity))
  · have hr1 : 1 ≤ r := le_of_lt (lt_of_not_ge hr)
    let z : ℂ := (u*x : ℝ) * Complex.I
    have hz : ‖z‖ = r := by simp [z, r, Real.norm_eq_abs]
    have hnorm2 : ‖(((u*x)^2/2 : ℝ) : ℂ)‖ = r^2/2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs]
    have ht := norm_sub_le (BoundedContinuousFunction.innerProbChar u x)
      (1 + z - (((u*x)^2/2 : ℝ) : ℂ))
    have ht2 := norm_sub_le (1 + z) (((u*x)^2/2 : ℝ) : ℂ)
    have ht3 := norm_add_le (1 : ℂ) z
    rw [norm_characteristicPhase] at ht
    rw [hnorm2] at ht2
    rw [norm_one, hz] at ht3
    have hr2 : r ≤ r^2 := by nlinarith
    have hr3 : 1 ≤ r^2 := by nlinarith
    change ‖BoundedContinuousFunction.innerProbChar u x - (1 + z - ((u*x)^2/2 : ℝ))‖ ≤ _
    nlinarith [mul_nonneg (Real.exp_pos 1).le (sq_nonneg r)]

/-- The scalar Gaussian step has a global second-order remainder. -/
theorem gaussianStep_taylor {a : ℝ} (ha : 0 ≤ a) :
    |Real.exp (-a) - (1-a)| ≤ (Real.exp 1 + 2) * a^2 := by
  by_cases h : a ≤ 1
  · have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-a : ℝ) : ℂ) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add,
      Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at hh
    have hcast : ‖Complex.exp (-(a : ℂ)) - (1 - (a : ℂ))‖ =
        |Real.exp (-a) - (1-a)| := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rw [← sub_eq_add_neg, hcast] at hh
    exact hh.trans (calc
      _ ≤ a^2 * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (sq_nonneg _)
      _ ≤ _ := by nlinarith [sq_nonneg a])
  · have ha1 : 1 ≤ a := le_of_lt (lt_of_not_ge h)
    have he : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h' : |Real.exp (-a) - (1-a)| ≤ 1 + (a-1) := by
      have h := abs_sub (Real.exp (-a)) (1-a)
      rw [abs_of_nonneg (Real.exp_pos _).le, abs_of_nonpos (by linarith : 1-a ≤ 0)] at h
      linarith
    have hsq : a ≤ a^2 := by nlinarith
    exact h'.trans (by nlinarith [mul_nonneg (Real.exp_pos 1).le (sq_nonneg a)])

section Measure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : MeasurableSpace Ω}

/-- A bounded adapted complex multiplier can be pulled outside a real
conditional expectation that is a deterministic constant. -/
theorem setIntegral_smul_of_condExp_const (hm : m ≤ mΩ) {g : Ω → ℝ} {G : Ω → ℂ}
    (hg : Integrable g μ) (hG : StronglyMeasurable[m] G)
    {c : ℝ} (he : μ[g | m] =ᵐ[μ] fun _ ↦ c)
    (hbound : ∀ ω, ‖G ω‖ ≤ 1) {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫ ω in A, g ω • G ω ∂μ) = c • ∫ ω in A, G ω ∂μ := by
  have hGm : AEStronglyMeasurable[mΩ] G μ := (hG.mono hm).aestronglyMeasurable
  have hI : Integrable (g • G) μ := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.smul hGm)
      (Eventually.of_forall fun ω ↦ ?_)
    change ‖g ω • G ω‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hbound ω) (norm_nonneg _)).trans_eq (mul_one _)
  have hp := condExp_smul_of_aestronglyMeasurable_right hg hI hG.aestronglyMeasurable
  have hce : μ[g • G | m] =ᵐ[μ] (fun ω ↦ c • G ω) := by
    filter_upwards [hp, he] with ω hω hz
    simp [hω, hz]
  change (∫ ω in A, (g • G) ω ∂μ) = _
  calc
    _ = ∫ ω in A, (μ[g • G | m]) ω ∂μ := (setIntegral_condExp hm hI hA).symm
    _ = ∫ ω in A, c • G ω ∂μ := setIntegral_congr_ae (hm A hA) (hce.mono fun _ h _ ↦ h)
    _ = _ := integral_smul c _

end Measure

end TruthMines.Core.Probability.Martingale
