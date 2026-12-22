module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeTaylor
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Operator-norm holomorphy of the supported transfer powers

The scalar estimate holds uniformly on the whole spectrum, so its L² multiplication
operator satisfies the same quadratic Taylor remainder estimate. This gives complex
differentiability in the norm topology of bounded operators.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology

variable (ν : Measure unitInterval) [IsFiniteMeasure ν]

private theorem slope_memLp {z : ℂ} (hz : z ∈ openHalf) : MemLp (slope z) ∞ ν := by
  apply MemLp.of_bound _ (1/z.re) (.of_forall (norm_slope_le hz))
  exact ((Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_subtype_coe)).mul
    (kernel_measurable z)).aestronglyMeasurable

private def derivative {z : ℂ} (hz : z ∈ openHalf) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL ν ∞ 2 2 ((slope_memLp ν hz).toLp (slope z))

private theorem derivative_ae {z : ℂ} (hz : z ∈ openHalf) (f : Lp ℂ 2 ν) :
    derivative ν hz f =ᵐ[ν] fun t => slope z t * f t :=
  holder_toLp_ae ν (slope_memLp ν hz) f

private theorem operator_remainder {z h : ℂ} (hz : z ∈ openHalf) (hh : ‖h‖ < z.re/2) :
    ‖power ν (z+h) - power ν z - h • derivative ν hz‖ ≤ (4/z.re)^2 * ‖h‖^2 := by
  have hz' : 0 < z.re := hz
  have hzh : z+h ∈ closedHalf := by
    change 0 ≤ z.re+h.re
    have := Complex.abs_re_le_norm h
    linarith [neg_abs_le h.re]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  change ∀ᵐ t ∂ν, ‖((power ν (z+h) f - power ν z f) - h • (derivative ν hz f)) t‖ ≤ _
  filter_upwards [Lp.coeFn_sub (power ν (z+h) f - power ν z f) (h • derivative ν hz f),
    Lp.coeFn_sub (power ν (z+h) f) (power ν z f), Lp.coeFn_smul h (derivative ν hz f),
    power_ae ν hzh f, power_ae ν (show z ∈ closedHalf from hz'.le) f,
    derivative_ae ν hz f] with t h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, Pi.smul_apply, h₄, h₅, h₆, smul_eq_mul]
  have he : kernel (z+h) t * f t - kernel z t * f t - h*(slope z t * f t) =
      (kernel (z+h) t - kernel z t - h*slope z t) * f t := by ring
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right (kernel_remainder hz hh t) (norm_nonneg _)

/-- Holomorphy on the open half-plane is differentiability in bounded-operator norm. -/
theorem power_holomorphic : DifferentiableOn ℂ (power ν) openHalf := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hd : HasDerivAt (power ν) (derivative ν hz) z := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine (IsBigO.of_bound ((4/z.re)^2) ?_).trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))
    have hr : 0 < z.re := hz
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < z.re/2 by positivity)] with h hh
    simp only [Metric.mem_ball, dist_zero_right] at hh
    simpa only [norm_pow] using operator_remainder ν hz hh
  exact hd.differentiableAt

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
