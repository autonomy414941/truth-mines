module

public import TruthMines.PlanarSlicing.Recovery

/-!
# The recovery kernel is a positive approximate identity
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable {s : ℝ} {u : ℂ}

lemma kernel_vanish (hu : s ≤ ‖u‖) : kernel s u = 0 := by
  rw [kernel, max_eq_right hu, sub_self]

lemma kernel_nonneg (s : ℝ) (hu : u ≠ 0) : 0 ≤ kernel s u :=
  sub_nonneg.mpr (log_le_log (norm_pos_iff.mpr hu) (le_max_right ..))

lemma kernel_int (hs : 0 < s) (h1 : s ≤ 1) : Integrable (kernel s) := by
  have hi : Integrable (fun u : ℂ => log ‖u‖) patch := by
    simpa using (patch_log (x := 0) (by simp)).1
  have hj : Integrable (fun u : ℂ => log (max s ‖u‖)) patch := by
    apply patch_int
    fun_prop (disch := intros; exact (lt_of_lt_of_le hs (le_max_left ..)).ne')
  have hk : Integrable ((closedBall (0:ℂ) 5).indicator (kernel s)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (hj.sub hi)
  apply hk.congr
  refine ae_of_all _ fun u => ?_
  by_cases hu : u ∈ closedBall (0:ℂ) 5
  · exact indicator_of_mem hu _
  rw [indicator_of_notMem hu]
  rw [mem_closedBall, dist_zero_right, not_le] at hu
  exact (kernel_vanish (by linarith)).symm

def mass := ∫ u, kernel 1 u

theorem mass_pos : 0 < mass := by
  have hs : ball (0:ℂ) 1 \ {0} ⊆ Function.support (kernel 1) := by
    rintro u ⟨hu,hn⟩
    rw [mem_ball, dist_zero_right] at hu
    have H := Real.log_neg (norm_pos_iff.mpr (show u ≠ 0 from hn)) hu
    rw [Function.mem_support, kernel, max_eq_left hu.le, log_one]
    linarith
  apply (integral_pos_iff_support_of_nonneg_ae (f := kernel 1)
    ((volume.ae_ne (0:ℂ)).mono fun _ hn => kernel_nonneg 1 hn)
    (kernel_int one_pos le_rfl)).mpr
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [measure_sdiff_null (measure_singleton _)]
  exact measure_ball_pos _ _ one_pos

lemma kernel_mass (hs : 0 < s) : (∫ u, kernel s u) = s^2 * mass := by
  have he : (fun u => kernel s (s • u)) =ᵐ[volume] kernel 1 := by
    filter_upwards [volume.ae_ne (0:ℂ)] with u hu
    have hn := norm_pos_iff.mpr hu
    rw [kernel, kernel, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      show max s (s * ‖u‖) = s * max 1 ‖u‖ by rw [mul_max_of_nonneg _ _ hs.le, mul_one],
      log_mul hs.ne' (by positivity), log_mul hs.ne' hn.ne']
    ring
  have H := integral_congr_ae he
  rw [Measure.integral_comp_smul volume, Complex.finrank_real_complex, smul_eq_mul,
    abs_of_pos (by positivity)] at H
  rw [mass, ← H, mul_inv_cancel_left₀ (by positivity)]

end TruthMines.PlanarSlicing
