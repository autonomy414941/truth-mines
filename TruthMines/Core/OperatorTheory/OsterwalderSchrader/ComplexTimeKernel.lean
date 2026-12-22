module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicModel
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Complex time of a transfer coordinate with a possible zero atom

For λ>0 the right-half-plane multiplier is exp(z log λ). At λ=0 it vanishes
even at z=0. Thus its value at zero time is the support projection, not an
unjustified identity when a positive contraction has a kernel.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

open MeasureTheory
open scoped ENNReal

/-- The right half-plane of contractive heat times and its imaginary boundary. -/
def closedHalf : Set ℂ := {z | 0 ≤ z.re}

/-- The open right half-plane, where operator norm holomorphy is asserted. -/
def openHalf : Set ℂ := {z | 0 < z.re}

/-- The supported complex transfer power. In particular the transfer zero never denotes
a state of energy zero; the zero-time multiplier ignores it. -/
def kernel (z : ℂ) (t : unitInterval) : ℂ :=
  if (t : ℝ) = 0 then 0 else Complex.exp (z * (Real.log (t : ℝ) : ℂ))

theorem kernel_measurable (z : ℂ) : Measurable (kernel z) := by
  unfold kernel
  apply Measurable.ite (measurableSet_singleton (0 : ℝ) |> measurable_subtype_coe)
  · exact measurable_const
  · fun_prop

theorem kernel_add (z w : ℂ) (t : unitInterval) :
    kernel (z+w) t = kernel z t * kernel w t := by
  by_cases h : (t : ℝ) = 0 <;> simp [kernel, h, add_mul, Complex.exp_add]

theorem kernel_star (z : ℂ) (t : unitInterval) :
    star (kernel z t) = kernel (star z) t := by
  by_cases h : (t : ℝ) = 0 <;> simp [kernel, h, ← Complex.exp_conj]

theorem norm_kernel_le_one {z : ℂ} (hz : z ∈ closedHalf) (t : unitInterval) :
    ‖kernel z t‖ ≤ 1 := by
  by_cases h : (t : ℝ) = 0
  · simp [kernel, h]
  · rw [kernel, ite_eq_right h, Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hz (Real.log_nonpos t.property.1 t.property.2)

theorem kernel_one (t : unitInterval) : kernel 1 t = (t.val : ℂ) := by
  by_cases h : (t : ℝ) = 0
  · simp [kernel, h]
  · have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm h)
    simp only [kernel, ite_eq_right h, one_mul, ← Complex.ofReal_exp, Real.exp_log ht]

theorem kernel_zero (t : unitInterval) : kernel 0 t = if (t : ℝ) = 0 then 0 else 1 := by
  simp [kernel]

theorem continuous_kernel_time (t : unitInterval) : Continuous (fun z => kernel z t) := by
  by_cases h : (t : ℝ) = 0
  · simp [kernel, h, continuous_const]
  · simp only [kernel, ite_eq_right h]
    fun_prop

/-- A Mathlib Hölder multiplier formed from a bounded measurable representative acts by
pointwise multiplication almost everywhere. Used for both the powers and their derivatives. -/
theorem holder_toLp_ae (ν : Measure unitInterval) {g : unitInterval → ℂ} (hg : MemLp g ∞ ν)
    (f : Lp ℂ 2 ν) :
    (ContinuousLinearMap.mul ℂ ℂ).holderL ν ∞ 2 2 (hg.toLp g) f =ᵐ[ν] fun t => g t * f t := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hg.toLp g) f,
    hg.coeFn_toLp] with t hm ht
  exact hm.trans (congrArg (· * f t) ht)

/-- Bounded measurable multipliers, unlike continuous tests on the closed interval,
accommodate oscillatory boundary values as λ tends to zero. -/
theorem kernelMemLp (ν : Measure unitInterval) [IsFiniteMeasure ν] (z : ℂ) (hz : z ∈ closedHalf) :
    MemLp (kernel z) ∞ ν :=
  MemLp.of_bound (kernel_measurable z).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_kernel_le_one hz))

/-- The canonical scalar L² multiplier. Values outside the closed right half-plane
are immaterial; the definition is total only so norm holomorphy has its standard type. -/
def power (ν : Measure unitInterval) [IsFiniteMeasure ν] (z : ℂ) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := by
  classical
  exact if h : z ∈ closedHalf then
    (ContinuousLinearMap.mul ℂ ℂ).holderL ν ∞ 2 2 ((kernelMemLp ν z h).toLp (kernel z))
  else 0

theorem power_ae (ν : Measure unitInterval) [IsFiniteMeasure ν] {z : ℂ} (hz : z ∈ closedHalf)
    (f : Lp ℂ 2 ν) : power ν z f =ᵐ[ν] fun t => kernel z t * f t := by
  rw [power, dite_eq_left hz]
  exact holder_toLp_ae ν (kernelMemLp ν z hz) f

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
