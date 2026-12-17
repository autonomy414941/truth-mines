import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A single-valued primitive for logarithmic reciprocity

On `Re z < 1` use the imaginary part of a dilogarithm plus a logarithmic
correction. This is the local formula for the Bloch–Wigner function, up to
an additive constant. Reflection gives a second chart.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

open Complex

variable {w : ℝ → ℂ} {v : ℂ} {t : ℝ}

theorem re_deriv (h : HasDerivAt w v t) :
    HasDerivAt (fun s => (w s).re) v.re t :=
  reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem im_deriv (h : HasDerivAt w v t) :
    HasDerivAt (fun s => (w s).im) v.im t :=
  imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem log_norm_deriv (h : HasDerivAt w v t) (hn : w t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖w s‖) (v / w t).re t := by
  have hc : (fun s => w s / w t) t ∈ slitPlane := by
    simpa only [div_self hn] using one_mem_slitPlane
  have he := (re_deriv ((h.div_const (w t)).clog_real hc)).add_const (Real.log ‖w t‖)
  simp only [div_self hn, div_one] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne hn] with s hs
  rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr hn),
    sub_add_cancel]

def differential (z v : ℂ) : ℝ :=
  Real.log ‖z‖ * (-v / (1-z)).im - Real.log ‖1-z‖ * (v / z).im

theorem differential_flip (z v : ℂ) : differential (1-z) (-v) = -differential z v := by
  simp only [differential, sub_sub_cancel, neg_neg, neg_sub]

private def logOne (z : ℂ) := log (1-z)

private theorem exists_li :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, z.re < 1 → HasDerivAt F (-dslope logOne 0 z) z := by
  let U := {z : ℂ | z.re < 1}
  have ho : IsOpen U := isOpen_lt continuous_re continuous_const
  have hc : Convex ℝ U := convex_halfSpace_lt reCLM.toLinearMap.isLinear 1
  have h0 : U ∈ 𝓝 (0:ℂ) := ho.mem_nhds (by simp [U])
  have hd : DifferentiableOn ℂ (fun z => -dslope logOne 0 z) U := by
    apply DifferentiableOn.neg
    apply (Complex.differentiableOn_dslope h0).mpr
    intro z hz
    exact ((differentiableAt_id.const_sub 1).clog
      (mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr (show z.re < 1 from hz))))).differentiableWithinAt
  obtain ⟨F, hf⟩ := hc.exists_forall_hasDerivWithinAt hd
  exact ⟨F, fun z hz => (hf z hz).hasDerivAt (ho.mem_nhds hz)⟩

private theorem correction_zero :
    ContinuousAt (fun z : ℂ => Real.log ‖z‖ * (logOne z).im) 0 := by
  have hd : DifferentiableAt ℂ logOne 0 := by
    apply (differentiableAt_id.const_sub 1).clog
    simp
  have hc : ContinuousAt (dslope logOne 0) 0 := continuousAt_dslope_same.mpr hd
  have hv : ContinuousAt (fun z : ℂ => Real.log ‖z‖ • z) 0 := by
    change Tendsto _ _ (𝓝 _)
    simp only [norm_zero, Real.log_zero, zero_smul]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hg := (Real.continuous_mul_log.comp (continuous_norm (E := ℂ))).norm.continuousAt
      (x := 0)
    simpa only [ContinuousAt, Function.comp_apply, norm_zero, zero_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), abs_zero, norm_smul, mul_comm] using hg
  have h0 : logOne 0 = 0 := by simp [logOne]
  convert continuous_im.continuousAt.comp (hv.mul hc) using 1
  funext z
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [smul_mul_assoc, Complex.smul_im, smul_eq_mul]
  by_cases hz : z = 0
  · simp [hz]
  rw [dslope_of_ne _ hz, slope_def_field, sub_zero, h0, sub_zero, mul_div_cancel₀ _ hz]

theorem local_primitive :
    ∃ D : ℂ → ℝ, (∀ z : ℂ, z.re < 1 → ContinuousAt D z) ∧
      ∀ {w : ℝ → ℂ} {v : ℂ} {t : ℝ}, HasDerivAt w v t → w t ≠ 0 → (w t).re < 1 →
        HasDerivAt (fun s => D (w s)) (differential (w t) v) t := by
  obtain ⟨F, hf⟩ := exists_li
  refine ⟨fun z => (F z).im + Real.log ‖z‖ * (logOne z).im, ?_, ?_⟩
  · intro z hz
    apply (continuous_im.continuousAt.comp (hf z hz).continuousAt).add
    by_cases hn : z = 0
    · exact hn.symm ▸ correction_zero
    exact (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hn)).mul
      (continuous_im.continuousAt.comp ((continuousAt_const.sub continuousAt_id).clog
        (mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr hz)))))
  · intro w v t hw hn hz
    have hc : 1 - w t ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr hz))
    have hg := (im_deriv ((hf _ hz).comp t hw)).add
      ((log_norm_deriv hw hn).mul (im_deriv ((hw.const_sub 1).clog_real hc)))
    have he : -dslope logOne 0 (w t) * v = -(log (1-w t) * (v / w t)) := by
      rw [dslope_of_ne _ hn, slope_def_field, sub_zero, show logOne 0 = 0 by simp [logOne],
        sub_zero]
      unfold logOne
      ring
    convert! hg using 1
    rw [he, neg_im, mul_im, log_re]
    unfold differential
    ring

end TruthMines.PlanarPhoton
