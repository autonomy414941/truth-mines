/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatConvolution
public import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Calculus.MeanValue

/-! # Heat convolution Hölder and smoothing estimates

Derivative cancellation against a constant input gives the true Hölder
smoothing estimate with scale t^((α−j)/2). No smoothness of the Hölder
input is needed. The approximate identity and spatial derivative
difference bounds will be integrated in the Schauder resolvent proof.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem heatConvolve_integrand_integrable {t : ℝ} (ht : 0 < t)
    {f : E → F} (hf : Continuous f) {M : ℝ} (_hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    Integrable (fun y => heatKernel t (x-y) • f y) := by
  have hK := (heatKernel_integrable (E := E) ht).comp_sub_left x
  apply (hK.mul_const M).mono'
    (((heatKernel_contDiff (E := E) t).continuous.comp
      (continuous_const.sub continuous_id)).smul hf).aestronglyMeasurable
  filter_upwards [] with y
  change ‖heatKernel t (x-y) • f y‖ ≤ heatKernel t (x-y)*M
  rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht _).le]
  exact mul_le_mul_of_nonneg_left (hb y) (heatKernel_pos ht _).le

omit [CompleteSpace F] in
/-- Heat convolution is a contraction in the supremum norm. -/
theorem norm_heatConvolve_le {t : ℝ} (ht : 0 < t) {f : E → F}
    {M : ℝ} (_hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    ‖heatConvolve t f x‖ ≤ M := by
  have hK := (heatKernel_integrable (E := E) ht).comp_sub_left x
  calc
    _ ≤ ∫ y : E, heatKernel t (x-y)*M := by
      apply norm_integral_le_of_norm_le (hK.mul_const M)
      filter_upwards [] with y
      rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht _).le]
      exact mul_le_mul_of_nonneg_left (hb y) (heatKernel_pos ht _).le
    _ = M := by rw [integral_mul_const, integral_sub_left_eq_self, integral_heatKernel ht, one_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [CompleteSpace F] in
private theorem holder_norm_sub {f : E → F} {H α : ℝ≥0}
    (h : HolderWith H α f) (x y : E) :
    ‖f y - f x‖ ≤ (H:ℝ) * ‖x-y‖ ^ (α:ℝ) := by
  have hh := h.dist_le y x
  simpa only [dist_eq_norm, norm_sub_rev y x] using hh

private theorem heatConvolve_sub_center {t : ℝ} (ht : 0 < t) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    heatConvolve t f x - f x = ∫ y : E, heatKernel t (x-y) • (f y-f x) := by
  calc
    _ = heatConvolve t f x - heatConvolve t (fun _ => f x) x := by rw [heatConvolve_const ht]
    _ = _ := by
      rw [heatConvolve, heatConvolve, ← integral_sub
        (heatConvolve_integrand_integrable ht hf hM hb x)
        (heatConvolve_integrand_integrable ht continuous_const (norm_nonneg _) (fun _ => le_rfl) x)]
      congr 1
      funext y
      rw [smul_sub]

/-- A quantitative approximation to the identity for actual Hölder input. -/
theorem norm_heatConvolve_sub_le {t : ℝ} (ht : 0 < t) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα : α ≤ 1) (hH : HolderWith H α f) (x : E) :
    ‖heatConvolve t f x-f x‖ ≤ (H:ℝ)*heatMoment E 0 α*t^((α:ℝ)/2) := by
  rw [heatConvolve_sub_center ht hf hM hb]
  have hI := (heatKernel_derivative_moment_integrable (E := E) ht 0 α hα).comp_sub_left x
  calc
    _ ≤ ∫ y : E, (H:ℝ) * (‖iteratedFDeriv ℝ 0 (heatKernel t) (x-y)‖ * ‖x-y‖^(α:ℝ)) := by
      apply norm_integral_le_of_norm_le (hI.const_mul _)
      filter_upwards [] with y
      rw [norm_smul, norm_iteratedFDeriv_zero]
      calc
        _ ≤ ‖heatKernel t (x-y)‖*((H:ℝ)*‖x-y‖^(α:ℝ)) :=
          mul_le_mul_of_nonneg_left (holder_norm_sub hH x y) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by
      let K : E → ℝ := fun z => ‖iteratedFDeriv ℝ 0 (heatKernel t) z‖ * ‖z‖^(α:ℝ)
      rw [integral_const_mul]
      change (H:ℝ) * (∫ z : E, K (x-z)) = _
      rw [integral_sub_left_eq_self K volume x]
      change (H:ℝ) * (∫ z : E, ‖iteratedFDeriv ℝ 0 (heatKernel t) z‖ * ‖z‖^(α:ℝ)) = _
      rw [heatKernel_moment_scaling ht 0 α]
      simp only [Nat.cast_zero, sub_zero]
      ring

private theorem heatJet_sub_center {t : ℝ} (ht : 0 < t) (n : ℕ)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    heatJet t (n+1) f x =
      ∫ y : E, heatJetIntegrand t (n+1) (fun y => f y-f x) x y := by
  nth_rw 1 [← sub_zero (heatJet t (n+1) f x), ← heatJet_const_succ ht n (f x) x]
  rw [heatJet, heatJet, ← integral_sub
    (heatJetIntegrand_integrable ht (n+1) hf hM hb x)
    (heatJetIntegrand_integrable ht (n+1) continuous_const (norm_nonneg _) (fun _ => le_rfl) x)]
  congr 1
  funext y
  let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin (n+1) => E) F
      (iteratedFDeriv ℝ (n+1) (heatKernel t) (x-y))
  exact (L.map_sub (f y) (f x)).symm

/-- Derivative smoothing bound. Only a genuine Hölder estimate on the
input is used, and the exponent in time comes from exact Gaussian scaling. -/
theorem norm_heatJet_succ_le {t : ℝ} (ht : 0 < t) (n : ℕ)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα : α ≤ 1) (hH : HolderWith H α f) (x : E) :
    ‖heatJet t (n+1) f x‖ ≤ (H:ℝ)*heatMoment E (n+1) α*
      t^(((α:ℝ)-(n+1:ℕ))/2) := by
  rw [heatJet_sub_center ht n hf hM hb]
  have hI := (heatKernel_derivative_moment_integrable (E := E) ht (n+1) α hα).comp_sub_left x
  calc
    _ ≤ ∫ y : E, (H:ℝ) * (‖iteratedFDeriv ℝ (n+1) (heatKernel t) (x-y)‖ * ‖x-y‖^(α:ℝ)) := by
      apply norm_integral_le_of_norm_le (hI.const_mul _)
      filter_upwards [] with y
      rw [heatJetIntegrand, ContinuousMultilinearMap.norm_smulRight]
      calc
        _ ≤ ‖iteratedFDeriv ℝ (n+1) (heatKernel t) (x-y)‖ *
          ((H:ℝ)*‖x-y‖^(α:ℝ)) :=
          mul_le_mul_of_nonneg_left (holder_norm_sub hH x y) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by
      let K : E → ℝ := fun z => ‖iteratedFDeriv ℝ (n+1) (heatKernel t) z‖ * ‖z‖^(α:ℝ)
      rw [integral_const_mul]
      change (H:ℝ) * (∫ z : E, K (x-z)) = _
      rw [integral_sub_left_eq_self K volume x]
      change (H:ℝ) * (∫ z : E, ‖iteratedFDeriv ℝ (n+1) (heatKernel t) z‖ * ‖z‖^(α:ℝ)) = _
      rw [heatKernel_moment_scaling ht (n+1) α]
      ring

/-- At any positive time, the second derivative has a Lipschitz estimate
using the third Gaussian derivative moment. -/
theorem heatJet_two_diff_le {t : ℝ} (ht : 0 < t) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα : α ≤ 1) (hH : HolderWith H α f) (x y : E) :
    ‖heatJet t 2 f x - heatJet t 2 f y‖ ≤
      (H:ℝ)*heatMoment E 3 α*t^(((α:ℝ)-3)/2)*‖x-y‖ := by
  let C : ℝ≥0 := ⟨(H:ℝ)*heatMoment E 3 α*t^(((α:ℝ)-3)/2),
    by have := heatMoment_nonneg (E := E) 3 α; positivity⟩
  have hh := lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (C := C)
    (fun x => (heatJet_hasFDerivAt ht 2 hf hM hb x).differentiableAt) (fun z => by
      rw [← NNReal.coe_le_coe, coe_nnnorm,
        (heatJet_hasFDerivAt ht 2 hf hM hb z).fderiv, LinearIsometryEquiv.norm_map]
      exact_mod_cast norm_heatJet_succ_le ht 2 hf hM hb hα hH z)
  have hxy := hh.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hxy
  change ‖heatJet t 2 f x - heatJet t 2 f y‖ ≤ (C:ℝ) * ‖x-y‖
  exact hxy

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
