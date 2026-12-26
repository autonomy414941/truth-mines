module

public import TruthMines.Results.AverageTrace.Outer

/-!
# Poisson-kernel comparison in the disk
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real
open scoped ComplexConjugate

open InnerProductSpace Metric Complex

variable {u v : ℂ} {f : ℂ → ℝ} {a L : ℝ}

lemma pk_pos (hu : ‖u‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ poissonKernel 0 u z := by
  simp only [poissonKernel_def,sub_zero,hz]
  exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)

lemma pk_integrable (hu : ‖u‖ < 1) (hf : HarmonicOnNhd f (closedBall 0 1)) :
    CircleIntegrable (poissonKernel 0 u • f) 0 1 := by
  apply ContinuousOn.circleIntegrable'
  refine ContinuousOn.smul ?_ (hf.continuousOn.mono ?_)
  · simp only [funext (poissonKernel_def 0 u),sub_zero]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    simp only [abs_one,mem_sphere,dist_zero_right] at hz
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by rintro rfl; linarith)))
  simp [sphere_subset_closedBall]

lemma harmonic_pos (hu : ‖u‖ < 1) (hf : HarmonicOnNhd f (closedBall 0 1))
    (h : ∀ z, ‖z‖ = 1 → 0 ≤ f z) : 0 ≤ f u := by
  rw [← hf.circleAverage_poissonKernel_smul (by simpa [mem_ball] using hu : u ∈ ball 0 1)]
  rw [← Real.circleAverage_const (c := (0:ℂ)) (R := 1) (a := (0:ℝ))]
  apply Real.circleAverage_mono (continuousOn_const.circleIntegrable') (pk_integrable hu hf)
  intro z hz
  simp only [abs_one,mem_sphere,dist_zero_right] at hz
  exact mul_nonneg (pk_pos hu hz) (h z hz)

lemma harnack (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hf : HarmonicOnNhd f (closedBall 0 1))
    (h : ∀ z, ‖z‖ = 1 → 0 ≤ f z)
    (hL : ∀ z, ‖z‖ = 1 → poissonKernel 0 u z ≤ L * poissonKernel 0 v z) :
    f u ≤ L * f v := by
  have he : Real.circleAverage (L • (poissonKernel 0 v • f)) 0 1 = L * f v := by
    rw [Real.circleAverage_smul,hf.circleAverage_poissonKernel_smul
      (by simpa [mem_ball] using hv : v ∈ ball 0 1)]
    rfl
  rw [← he,← hf.circleAverage_poissonKernel_smul (by simpa [mem_ball] using hu : u ∈ ball 0 1)]
  refine Real.circleAverage_mono (pk_integrable hu hf) (pk_integrable hv hf).const_smul ?_
  intro z hz
  simp only [abs_one,mem_sphere,dist_zero_right] at hz
  change poissonKernel 0 u z * f z ≤ L * (poissonKernel 0 v z * f z)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hL z hz) (h z hz)

lemma pk_ratio (hu : ‖u‖ < 1) (hv : ‖v‖ = ‖u‖) (h : ‖u-v‖ ≤ L*(1-‖u‖))
    (hL : 0 ≤ L) (z : ℂ) (hz : ‖z‖ = 1) :
    poissonKernel 0 u z ≤ (1+L)^2 * poissonKernel 0 v z := by
  have ht := norm_sub_norm_le z u
  rw [hz] at ht
  have he : ‖z-v‖ ≤ (1+L)*‖z-u‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub z u v, mul_le_mul_of_nonneg_left ht hL]
  have h₁ : 0 < ‖z-u‖ := by linarith
  have h₂ : 0 < ‖z-v‖ := by linarith [norm_sub_norm_le z v]
  simp only [poissonKernel_def,sub_zero,hz,hv]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow] at hh
  linarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 1^2 - ‖u‖^2 by nlinarith [norm_nonneg u])]

lemma pk_center (hu : ‖u‖ < 1) (z : ℂ) (hz : ‖z‖ = 1) :
    poissonKernel 0 u z ≤ 2/(1-‖u‖) * poissonKernel 0 0 z := by
  have ht := norm_sub_norm_le z u
  rw [hz] at ht
  have h₁ : 0 < ‖z-u‖ := by linarith
  have h₂ : 0 < 1-‖u‖ := by linarith
  simp [poissonKernel_def,hz]
  rw [div_le_div_iff₀ (by positivity) h₂]
  nlinarith [pow_le_pow_left₀ h₂.le ht 2,
    mul_le_mul_of_nonneg_right hu.le (sq_nonneg (1-‖u‖))]

end

end TruthMines.Results.AverageTrace
