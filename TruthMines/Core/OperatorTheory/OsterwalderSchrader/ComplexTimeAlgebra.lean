module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeModel

/-!
# The supported half-plane multiplication law

All identities are on Mathlib's genuine complex L² space for an arbitrary finite
spectral measure. The adjoint conjugates time and one heat step is the original
coordinate multiplier, even in the presence of a point mass at zero.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

open MeasureTheory CyclicSpectrum
open scoped ComplexConjugate

variable (ν : Measure unitInterval) [IsFiniteMeasure ν]

theorem zero_mem_half : (0:ℂ) ∈ closedHalf := by change 0 ≤ (0 : ℂ).re; simp

theorem one_mem_half : (1:ℂ) ∈ closedHalf := zero_le_one

theorem add_mem_half {z w : ℂ} (hz : z ∈ closedHalf) (hw : w ∈ closedHalf) :
    z+w ∈ closedHalf := by
  change 0 ≤ (z+w).re
  exact add_nonneg hz hw

theorem star_mem_half {z : ℂ} (hz : z ∈ closedHalf) : star z ∈ closedHalf := hz

theorem power_contracts {z : ℂ} (hz : z ∈ closedHalf) : ‖power ν z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [power_ae ν hz f] with t ht
  rw [ht, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_kernel_le_one hz t)

theorem power_add {z w : ℂ} (hz : z ∈ closedHalf) (hw : w ∈ closedHalf) :
    power ν (z+w) = power ν z * power ν w := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change power ν (z+w) f =ᵐ[ν] power ν z (power ν w f)
  filter_upwards [power_ae ν (add_mem_half hz hw) f, power_ae ν hz (power ν w f),
    power_ae ν hw f] with t ht h₁ h₂
  rw [ht, h₁, h₂, kernel_add, mul_assoc]

theorem power_star {z : ℂ} (hz : z ∈ closedHalf) : star (power ν z) = power ν (star z) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [power_ae ν (star_mem_half hz) f, power_ae ν hz g] with t hf hg
  rw [hf, hg]
  change g t * star (kernel (star z) t * f t) = kernel z t * g t * star (f t)
  rw [star_mul, kernel_star, star_star]
  ring

theorem power_one : power ν 1 = timeMultiplication ν := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [power_ae ν one_mem_half f, timeMultiplication_ae ν f] with t hc ht
  rw [hc, ht, kernel_one]

/-- The nullspace of the support projection is exactly the nullspace of one transfer step. -/
theorem support_null_iff (f : Lp ℂ 2 ν) : power ν 0 f = 0 ↔ timeMultiplication ν f = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  have h₀ := power_ae ν zero_mem_half f
  have h₁ := timeMultiplication_ae ν f
  constructor
  · intro h
    filter_upwards [h, h₀, h₁] with t he hs ht
    by_cases hzero : (t : ℝ) = 0
    · simp [ht, hzero]
    · have hf : f t = 0 := by simpa [hs, kernel_zero, hzero] using he
      simp [ht, hf]
  · intro h
    filter_upwards [h, h₀, h₁] with t he hs ht
    by_cases hzero : (t : ℝ) = 0
    · simp [hs, kernel_zero, hzero]
    · have h₀' : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzero
      have hf : f t = 0 := (mul_eq_zero.mp (ht.symm.trans he)).resolve_left h₀'
      simp [hs, kernel_zero, hzero, hf]

/-- All absent-zero sectors, and only those sectors, have no defect in the identity at zero. -/
theorem support_eq_one_iff : power ν 0 = 1 ↔ ν {(0 : unitInterval)} = 0 := by
  constructor
  · intro he
    let oneTest := ContinuousMap.toLp 2 ν ℂ (1 : C(unitInterval, ℂ))
    have h₁ := ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) (1 : C(unitInterval, ℂ))
    have h₀ := power_ae ν zero_mem_half oneTest
    have hi : power ν 0 oneTest = oneTest := congrArg (fun A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν => A oneTest) he
    rw [hi] at h₀
    have hne : ∀ᵐ t ∂ν, t ∉ ({(0 : unitInterval)} : Set unitInterval) := by
      filter_upwards [h₀, h₁] with t ha hb
      intro h
      change t = (0 : unitInterval) at h
      subst t
      change oneTest 0 = (1 : ℂ) at hb
      change oneTest 0 = kernel 0 0 * oneTest 0 at ha
      simp [kernel_zero, hb] at ha
    simpa using (ae_iff.mp hne)
  · intro hz
    have hne : ∀ᵐ t ∂ν, t ∉ ({(0 : unitInterval)} : Set unitInterval) := ae_iff.mpr (by simpa using hz)
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [power_ae ν zero_mem_half f, hne] with t hp ht
    have ht' : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
    simpa [kernel_zero, ht'] using hp

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
