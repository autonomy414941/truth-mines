/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientAreaDefect
import Mathlib.Tactic

/-! # Additive interior Harnack estimate with bounded signed source

A one-sided upper bound and a normalized central value control the
local mass of the nonnegative complementary field by the true Green
formula. The signed interior Green estimate then controls its pointwise
values on the smaller disk. Everything is local; no condition on the
function or source outside the indicated domain is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem diskLog_mass_bound {r : ℝ} (hr : 0<r) :
    (∫ y in ball (0:Plane) r,diskLog r y)≤surfaceMass*r^2 := by
  have H := inverseDiskKernel_integral hr
  unfold inverseDiskKernel at H
  rw [integral_indicator measurableSet_ball] at H
  have hI := continuous_mul_invNorm_integrableOn (f:=fun _=>1) continuous_const hr
  have hi : IntegrableOn (fun y : Plane=>‖y‖⁻¹) (ball 0 r) := by simpa using hI
  calc
    _ ≤ ∫ y in ball (0:Plane) r,r*‖y‖⁻¹ :=
      setIntegral_mono_on (diskLog_integrableOn hr) (hi.const_mul _) measurableSet_ball
        (fun y hy=>diskLog_le_inv hr hy)
    _ = _ := by rw [integral_const_mul,H]; ring

private theorem bounded_log_source {w : Plane→ℝ} (hw : ContDiff ℝ ∞ w)
    {r M : ℝ} (hr : 0<r) (hM : 0≤M) (x : Plane)
    (hL : ∀ y∈ball x r,|Laplacian.laplacian w y|≤M) :
    (∫ y in ball x r,|Laplacian.laplacian w y| * diskLog r (y-x))≤
      surfaceMass*M*r^2 := by
  have hi := diskLog_translate_mul_integrable (x:=x) (laplacian_continuous hw).abs hr
  have h' := (integrableOn_ball_translate (z:=x) (diskLog_integrableOn hr)).const_mul M
  calc
    _ ≤ ∫ y in ball x r,M*diskLog r (y-x) := by
      apply setIntegral_mono_on hi h' measurableSet_ball
      intro y hy
      exact mul_le_mul_of_nonneg_right (hL y hy) (diskLog_nonneg hr (by
        simpa [mem_ball,dist_eq_norm] using hy))
    _ = M*(∫ y in ball (0:Plane) r,diskLog r y) := by
      rw [integral_const_mul,integral_ball_sub_translate]
    _ ≤ M*(surfaceMass*r^2) := mul_le_mul_of_nonneg_left (diskLog_mass_bound hr) hM
    _ = _ := by ring

/-- The signed Green formula at the normalization point bounds the
mass of a nonnegative smooth field from its central value. -/
theorem bounded_source_center_mass {w : Plane→ℝ} (hw : ContDiff ℝ ∞ w)
    {r M : ℝ} (hr : 0<r) (hM : 0≤M)
    (hL : ∀ y∈ball (0:Plane) r,|Laplacian.laplacian w y|≤M) :
    (∫ y in ball (0:Plane) r,w y) ≤
      (r^2/2)*surfaceMass*(w 0+M*r^2) := by
  have hpt (t : ℝ) (ht : t∈Ioo 0 r) :
      sphereIntegral w t≤surfaceMass*(w 0+M*r^2) := by
    have H := sphereIntegral_sub_center_eq_log hw ht.1
    have H' := diskLog_integral_abs_le (laplacian_continuous hw) ht.1 le_rfl
    have hsrc := bounded_log_source hw ht.1 hM (0:Plane)
      (fun y hy=>hL y (ball_subset_ball ht.2.le hy))
    simp only [sub_zero] at hsrc
    have E : surfaceMass*M*t^2≤surfaceMass*M*r^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2)
        (mul_nonneg surfaceMass_pos.le hM)
    nlinarith [le_abs_self (∫ y in ball (0:Plane) t,Laplacian.laplacian w y*diskLog t y)]
  have hc : Continuous (fun t=>t*sphereIntegral w t) :=
    continuous_id.mul (continuous_sphereIntegral hw.continuous)
  have hconst : Continuous (fun t:ℝ=>t*(surfaceMass*(w 0+M*r^2))) :=
    continuous_id.mul continuous_const
  have H := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hr.le
    (hc.intervalIntegrable _ _) (hconst.intervalIntegrable _ _)
    (fun t ht=>mul_le_mul_of_nonneg_left (hpt t ht) ht.1.le)
  have hball := integral_ball_eq_interval (n:=2) (by decide) hw.continuous hr.le
  simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one] at hball
  rw [hball]
  change (∫ t in 0..r,t*sphereIntegral w t)≤_
  refine H.trans_eq ?_
  rw [intervalIntegral.integral_mul_const,show (∫ t in (0:ℝ)..r,t)=r^2/2 by simp]
  ring

/-- Explicit symmetric bound for the normalized, one-sided field.
The only source hypothesis is an absolute Laplacian bound. -/
theorem bounded_source_additive_harnack {R M U : ℝ}
    (hR : 0<R) (hM : 0≤M) (hU : 0≤U) {σ : Plane→ℝ}
    (hσ : ContDiffOn ℝ ∞ σ (ball 0 (4*R)))
    (hval : ∀ x∈ball (0:Plane) (4*R),σ x≤U) (h0 : σ 0=0)
    (hLap : ∀ x∈ball (0:Plane) (4*R),|Laplacian.laplacian σ x|≤M)
    {x : Plane} (hx : x∈closedBall (0:Plane) R) :
    |σ x|≤5*U+17*M*R^2 := by
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension
    (by positivity : 0<3*R) (by linarith : 3*R<4*R) hσ
  let w : Plane→ℝ := fun y=>U-v y
  have hw : ContDiff ℝ ∞ w := contDiff_const.sub hv
  have hw0 : w 0=U := by
    unfold w
    rw [he (mem_closedBall_self (by positivity : 0≤3*R)),h0,sub_zero]
  have hnon (y : Plane) (hy : y∈ball (0:Plane) (3*R)) : 0≤w y := by
    unfold w
    rw [he (ball_subset_closedBall hy)]
    exact sub_nonneg.mpr (hval y (ball_subset_ball (by linarith) hy))
  have hL (y : Plane) (hy : y∈ball (0:Plane) (3*R)) :
      |Laplacian.laplacian w y|≤M := by
    have h1 : ContDiffAt ℝ 2 (fun _ : Plane=>U) y := contDiffAt_const
    have h2 : ContDiffAt ℝ 2 v y := (hv.of_le (by simp)).contDiffAt
    change |Laplacian.laplacian ((fun _ : Plane=>U)-v) y|≤M
    rw [h1.laplacian_sub h2]
    simp only [InnerProductSpace.laplacian_const,Pi.zero_apply,zero_sub,abs_neg,hlap hy]
    exact hLap y (ball_subset_ball (by linarith) hy)
  have hmass := bounded_source_center_mass hw (by positivity : 0<2*R) hM
    (fun y hy=>hL y (ball_subset_ball (by linarith) hy))
  rw [hw0] at hmass
  have hx' : x∈ball (0:Plane) (3*R) := closedBall_subset_ball (by linarith) hx
  have hsub : ball x R⊆ball (0:Plane) (2*R) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have h := mem_closedBall.mp hx
    linarith [dist_triangle y x (0:Plane)]
  have hMass : (∫ y in ball x R,|w y|) ≤
      ((2*R)^2/2)*surfaceMass*(U+M*(2*R)^2) := by
    have E : (∫ y in ball x R,|w y|) = ∫ y in ball x R,w y := by
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      exact abs_of_nonneg (hnon y (ball_subset_ball (by linarith) (hsub hy)))
    rw [E]
    exact (setIntegral_mono_set (continuous_integrableOn_ball hw.continuous 0 (2*R))
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with y hy
          exact hnon y (ball_subset_ball (by linarith) hy))
      (Eventually.of_forall hsub)).trans hmass
  have hlog := bounded_log_source hw hR hM x
    (fun y hy=>hL y (ball_subset_ball (by linarith) (hsub hy)))
  have H := green_abs_mean_bound (z:=x) hR (by linarith : R<2*R) hw.contDiffOn
  have H' : surfaceMass*|w x| ≤
      2/R^2*(((2*R)^2/2)*surfaceMass*(U+M*(2*R)^2))+surfaceMass*M*R^2 :=
    H.trans (add_le_add (mul_le_mul_of_nonneg_left hMass (by positivity)) hlog)
  have hB : |w x|≤4*U+17*M*R^2 := by
    apply (mul_le_mul_iff_of_pos_left surfaceMass_pos).mp
    refine H'.trans_eq ?_
    field_simp [hR.ne']
    ring
  have E : σ x=U-w x := by
    unfold w
    rw [sub_sub_cancel,he (ball_subset_closedBall hx')]
  rw [E]
  exact (abs_sub_le _ _ _ : |U-w x|≤|U-0|+|0-w x|).trans (by
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg hU]
    linarith)

/-- The constant is uniform before the choice of smooth local field. -/
theorem exists_bounded_source_additive_harnack {R M U : ℝ}
    (hR : 0<R) (hM : 0≤M) (hU : 0≤U) :
    ∃ C≥0,∀ σ : Plane→ℝ,
      ContDiffOn ℝ ∞ σ (ball 0 (4*R)) →
      (∀ x∈ball (0:Plane) (4*R),σ x≤U) →
      σ 0=0 →
      (∀ x∈ball (0:Plane) (4*R),|Laplacian.laplacian σ x|≤M) →
      ∀ x∈closedBall (0:Plane) R,|σ x|≤C :=
  ⟨5*U+17*M*R^2,by positivity,fun _ hσ hv h0 hL _ hx=>
    bounded_source_additive_harnack hR hM hU hσ hv h0 hL hx⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
