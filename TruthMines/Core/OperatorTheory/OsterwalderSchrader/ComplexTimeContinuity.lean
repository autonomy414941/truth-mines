module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeKernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Strong continuity up to the imaginary boundary for the supported transfer

No uniform continuity assertion is made at boundary time. At each spectral point
the multiplier varies continuously, and four times the square of the input
provides an integrable majorant for the Hilbert distance.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

open MeasureTheory Filter
open scoped Topology

variable (ν : Measure unitInterval) [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
private theorem norm_sq_L2 (f : Lp ℂ 2 ν) : ‖f‖^2 = ∫ t, ‖f t‖^2 ∂ν := by
  apply Complex.ofReal_injective
  calc
    _ = inner ℂ f f := by simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    _ = ∫ t, inner ℂ (f t) (f t) ∂ν := L2.inner_def _ _
    _ = ∫ t, ((‖f t‖^2 : ℝ) : ℂ) ∂ν := integral_congr_ae (ae_of_all _ fun t => by
      change inner ℂ (f t) (f t) = ((‖f t‖^2 : ℝ) : ℂ)
      simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl)
    _ = _ := integral_ofReal

private theorem power_dist_sq (f : Lp ℂ 2 ν) {z w : ℂ} (hz : z ∈ closedHalf) (hw : w ∈ closedHalf) :
    ‖power ν z f - power ν w f‖^2 =
      ∫ t, ‖kernel z t - kernel w t‖^2 * ‖f t‖^2 ∂ν := by
  rw [norm_sq_L2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (power ν z f) (power ν w f), power_ae ν hz f, power_ae ν hw f]
    with t hs h₁ h₂
  rw [hs, Pi.sub_apply, h₁, h₂, ← sub_mul, norm_mul, mul_pow]

/-- Strong, including boundary-to-boundary continuity on each input vector; a transfer atom
at zero is already removed at *all* times, including at the origin. -/
theorem power_strongContinuous (f : Lp ℂ 2 ν) : ContinuousOn (fun z => power ν z f) closedHalf := by
  intro w hw
  let F : ℂ → unitInterval → ℝ := fun z t => ‖kernel z t-kernel w t‖^2 * ‖f t‖^2
  have hc : ContinuousOn (fun z => ∫ t, F z t ∂ν) closedHalf := by
    apply continuousOn_of_dominated (bound := fun t => 4 * ‖f t‖ ^ 2)
    · intro z _
      exact (((kernel_measurable z).sub (kernel_measurable w)).norm.pow_const 2).aestronglyMeasurable.mul
        (((Lp.memLp f).aemeasurable.norm.pow_const 2).aestronglyMeasurable)
    · intro z hz
      refine ae_of_all _ fun t => ?_
      have hn : ‖kernel z t-kernel w t‖ ≤ 2 := (norm_sub_le _ _).trans
        (by linarith [norm_kernel_le_one hz t, norm_kernel_le_one hw t])
      have hn' : ‖kernel z t-kernel w t‖^2 ≤ (4:ℝ) := by
        nlinarith [norm_nonneg (kernel z t-kernel w t)]
      change ‖‖kernel z t - kernel w t‖ ^ 2 * ‖f t‖^2‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hn' (sq_nonneg _)
    · exact (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable |>.mp (Lp.memLp f)).const_mul 4
    · exact ae_of_all _ fun t =>
        (((continuous_kernel_time t).sub continuous_const).norm.pow 2 |>.mul continuous_const).continuousOn
  have hi : (∫ t, F w t ∂ν) = 0 := by simp [F]
  have ht := hc w hw
  rw [ContinuousWithinAt, hi] at ht
  have hsq : Tendsto (fun z => ‖power ν z f - power ν w f‖ ^ 2) (𝓝[closedHalf] w) (𝓝 0) :=
    ht.congr' (mem_of_superset self_mem_nhdsWithin fun z hz => (power_dist_sq ν f hz hw).symm)
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hroot

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
