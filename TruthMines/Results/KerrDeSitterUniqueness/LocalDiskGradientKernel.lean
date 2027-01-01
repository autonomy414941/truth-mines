/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSuperharmonic
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskYoung

/-! # Segment FTC and the local inverse-distance gradient kernel

In dimension two the radial Jacobian cancels the inverse distance. The
deviation from a disk mean is bounded by a genuine convolution of the
gradient on a larger disk with the locally integrable inverse-distance
kernel. This is the disk segment estimate used before Young's inequality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

theorem continuous_mul_invNorm_integrableOn {f : Plane → ℝ} (hf : Continuous f)
    {D : ℝ} (hD : 0 < D) :
    IntegrableOn (fun x => f x * ‖x‖⁻¹) (ball 0 D) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) D).exists_bound_of_continuousOn hf.continuousOn
  refine ((integrableOn_norm_rpow hD (p:=1) (by norm_num)).const_mul (max C 0)).mono'
    (hf.measurable.mul continuous_norm.measurable.inv).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  change |f x * ‖x‖⁻¹| ≤ _
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have h := mul_le_mul_of_nonneg_right ((hC x (ball_subset_closedBall hx)).trans (le_max_left C 0))
    (inv_nonneg.mpr (norm_nonneg x))
  simpa [Real.rpow_neg (norm_nonneg x),Real.rpow_one] using h

theorem inverse_distance_polar {f : Plane → ℝ} (hf : Continuous f) {D : ℝ} (hD : 0 < D) :
    (∫ x in ball (0:Plane) D, f x * ‖x‖⁻¹) = ∫ t in 0..D, sphereIntegral f t := by
  let g := (ball (0:Plane) D).indicator (fun x => f x*‖x‖⁻¹)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_ball).mpr
    (continuous_mul_invNorm_integrableOn hf hD)
  rw [← integral_indicator measurableSet_ball,integral_polar (n:=2) (by decide) hg]
  rw [intervalIntegral.integral_of_le hD.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0<t
  · rw [indicator_of_mem (show t∈Ioi (0:ℝ) from ht)]
    by_cases htr : t<D
    · rw [indicator_of_mem (show t∈Ioo (0:ℝ) D from ⟨ht,htr⟩)]
      have hs : sphereIntegral g t = sphereIntegral f t * t⁻¹ := by
        unfold sphereIntegral
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with w
        have hn : ‖t • (w:Plane)‖ = t := by rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos ht,mul_one]
        rw [show g (t • (w:Plane)) = f (t • (w:Plane))*‖t • (w:Plane)‖⁻¹ by
          unfold g
          rw [indicator_of_mem]
          rwa [mem_ball_zero_iff,hn],hn]
      rw [hs]
      simp only [Nat.reduceSubDiff,pow_one]
      field_simp [ht.ne']
    · rw [indicator_of_notMem (fun h : t∈Ioo 0 D => htr h.2)]
      have hs : sphereIntegral g t = 0 := by
        unfold sphereIntegral
        have hh : (fun w : UnitSphere 2 => g (t • (w:Plane))) = fun _ => (0:ℝ) := by
          funext w
          apply indicator_of_notMem
          rw [mem_ball_zero_iff,norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos ht,mul_one]
          exact htr
        simp [hh]
      simp [hs]
  · rw [indicator_of_notMem (show t∉Ioi (0:ℝ) from ht),indicator_of_notMem (fun h : t∈Ioo 0 D => ht h.1)]

def gradientMagnitude (u : Plane → ℝ) (x : Plane) : ℝ := ‖fderiv ℝ u x‖

theorem gradientMagnitude_continuous {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (gradientMagnitude u) := (hu.continuous_fderiv (by simp)).norm

private theorem rayFTC {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {r D : ℝ} (hr : 0 ≤ r) (hrD : r ≤ D) (w : UnitSphere 2) :
    |u (r • (w:Plane))-u 0| ≤ ∫ t in 0..D, gradientMagnitude u (t • (w:Plane)) := by
  let f (t : ℝ) := fderiv ℝ u (t • (w:Plane)) w
  have hc : Continuous f := ((hu.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s => u (s • (w:Plane))) (f t) t := by
    have hd' : HasDerivAt (fun s : ℝ => s • (w:Plane)) (w:Plane) t := by
      simpa using (hasDerivAt_id t).smul_const (w:Plane)
    exact ((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hd' 
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 r)
  simp only [zero_smul] at h
  rw [← h, ← Real.norm_eq_abs]
  have hg : Continuous (fun t => gradientMagnitude u (t • (w:Plane))) :=
    (gradientMagnitude_continuous hu).comp (show Continuous (fun t : ℝ => t • (w:Plane)) by fun_prop)
  calc
    _ ≤ ∫ t in 0..r, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ t in 0..r, gradientMagnitude u (t • (w:Plane)) :=
      intervalIntegral.integral_mono_on hr (hc.norm.intervalIntegrable 0 r) (hg.intervalIntegrable 0 r)
        (fun t _ => by simpa [f,gradientMagnitude,unitSphere_norm] using
          (fderiv ℝ u (t • (w:Plane))).le_opNorm (w:Plane))
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hr hrD
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hg.intervalIntegrable 0 D)

private theorem sphere_rayFTC {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hrD : r ≤ D) :
    sphereIntegral (fun x => |u x-u 0|) r ≤ ∫ t in 0..D, sphereIntegral (gradientMagnitude u) t := by
  let F (p : UnitSphere 2 × ℝ) := gradientMagnitude u (p.2 • (p.1:Plane))
  let μ := (volume:Measure ℝ).restrict (Ioc 0 D)
  have hF : Continuous F :=
    (gradientMagnitude_continuous hu).comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  have hFi : Integrable F ((surfaceMeasure 2).prod μ) := by
    obtain ⟨C,hC⟩ := ((isCompact_univ (X:=UnitSphere 2)).prod (show IsCompact (Icc 0 D) from isCompact_Icc)).exists_bound_of_continuousOn hF.continuousOn
    refine (integrable_const (max C 0)).mono' hF.aestronglyMeasurable ?_
    have hAE : ∀ᵐ t ∂μ, t ∈ Ioc 0 D := ae_restrict_mem measurableSet_Ioc
    have hprod : ∀ᵐ p ∂(surfaceMeasure 2).prod μ, p.2∈Ioc 0 D :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.preimage measurable_snd)).2
        (Filter.Eventually.of_forall fun _ => hAE)
    filter_upwards [hprod] with p hp
    exact (hC p ⟨mem_univ _,Ioc_subset_Icc_self hp⟩).trans (le_max_left _ _)
  have hswap := integral_integral_swap (f:=fun w t => F (w,t)) hFi
  unfold sphereIntegral
  rw [intervalIntegral.integral_of_le hD.le]
  rw [← hswap]
  apply integral_mono
  · have hc : Continuous (fun w : UnitSphere 2 => |u (r • (w:Plane))-u 0|) := by fun_prop
    exact sphere_integrable hc
  · exact hFi.integral_prod_left
  · intro w
    simpa [F,μ,intervalIntegral.integral_of_le hD.le] using rayFTC hu hr hrD w

/-- Polar FTC with the actual Jacobian and inverse-distance kernel. -/
theorem integral_abs_diff_center_le {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {D : ℝ} (hD : 0 < D) :
    (∫ x in ball (0:Plane) D, |u x-u 0|) ≤
      D^2/2 * ∫ x in ball (0:Plane) D, gradientMagnitude u x * ‖x‖⁻¹ := by
  have hc' : Continuous (fun x => |u x-u 0|) := (hu.continuous.sub continuous_const).abs
  rw [integral_ball_eq_interval (n:=2) (by decide) hc' hD.le,
    inverse_distance_polar (gradientMagnitude_continuous hu) hD]
  let H := ∫ t in 0..D, sphereIntegral (gradientMagnitude u) t
  have hc := continuous_sphereIntegral hc'
  have hle := intervalIntegral.integral_mono_on (μ:=volume) hD.le
    ((continuous_id.mul hc).intervalIntegrable 0 D)
    ((continuous_id.mul (continuous_const (y:=H))).intervalIntegrable 0 D)
    (fun t ht => mul_le_mul_of_nonneg_left (sphere_rayFTC hu hD ht.1 ht.2) ht.1)
  change (∫ t in 0..D, t*sphereIntegral (fun x => |u x-u 0|) t) ≤
    ∫ t in 0..D, t*H at hle
  rw [intervalIntegral.integral_mul_const] at hle
  have he : (∫ t in 0..D, t) = D^2/2 := by simp
  rw [he] at hle
  simpa [sphereSurfaceIntegral,H] using hle

def diskMean (u : Plane → ℝ) (c : Plane) (R : ℝ) : ℝ :=
  (∫ y in ball c R, u y) / volume.real (ball c R)

def inverseDiskKernel (D : ℝ) (x : Plane) : ℝ :=
  (ball (0:Plane) D).indicator (fun y => ‖y‖⁻¹) x

def diskGradient (u : Plane → ℝ) (c : Plane) (R : ℝ) (x : Plane) : ℝ :=
  (ball c R).indicator (gradientMagnitude u) x

theorem inverseDiskKernel_nonneg (D : ℝ) (x : Plane) : 0 ≤ inverseDiskKernel D x := by
  unfold inverseDiskKernel
  by_cases hx : x∈ball (0:Plane) D <;> simp [indicator,hx,inv_nonneg.mpr (norm_nonneg x)]

theorem diskGradient_nonneg (u : Plane → ℝ) (c : Plane) (R : ℝ) (x : Plane) : 0 ≤ diskGradient u c R x := by
  unfold diskGradient
  by_cases hx : x∈ball c R <;> simp [indicator,hx,gradientMagnitude]

theorem inverseDiskKernel_measurable (D : ℝ) : Measurable (inverseDiskKernel D) :=
  continuous_norm.measurable.inv.indicator measurableSet_ball

theorem diskGradient_measurable {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (c : Plane) (R : ℝ) :
    Measurable (diskGradient u c R) :=
  (gradientMagnitude_continuous hu).measurable.indicator measurableSet_ball

theorem diskMean_deviation_le_kernel {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0 < R) {c x : Plane} (hx : x ∈ ball c R) :
    |u x-diskMean u c R| ≤ (4/surfaceMass) *
      ∫ y, inverseDiskKernel (2*R) (x-y) * diskGradient u c (3*R) y := by
  -- Compare the disk-mean deviation by the integral of vertex differences,
  -- enlarge to the ball centered at x, and apply the polar FTC bound.
  let m := volume.real (ball c R)
  have hm : m = surfaceMass*R^2/2 := by
    dsimp [m]
    rw [surfaceMass_eq_two_pi,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=1)
      (show Module.finrank ℝ Plane = 2*1 by simp)]
    simp [ENNReal.toReal_ofReal,hR.le,Real.pi_nonneg]
    ring
  have hmpos : 0 < m := by rw [hm]; exact div_pos (mul_pos surfaceMass_pos (sq_pos_of_pos hR)) (by norm_num)
  have hsub : ball c R ⊆ ball x (2*R) := by
    intro y hy
    rw [mem_ball] at *
    linarith [dist_triangle y c x,dist_comm c x]
  have hsub' : ball x (2*R) ⊆ ball c (3*R) := by
    intro y hy
    rw [mem_ball] at *
    linarith [dist_triangle y x c]
  have hmean : m*|u x-diskMean u c R| ≤ ∫ y in ball c R, |u y-u x| := by
    have he : m*(u x-diskMean u c R) = ∫ y in ball c R, u x-u y := by
      rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) (continuous_integrableOn_ball hu.continuous c R)]
      simp only [integral_const,smul_eq_mul]
      unfold diskMean
      have hμ : (volume.restrict (ball c R)).real univ = m := by simp [measureReal_def,m]
      rw [hμ]
      change m*(u x-(∫ y in ball c R, u y)/m) = m*u x-_
      field_simp [hmpos.ne']
    calc
      _ = |m*(u x-diskMean u c R)| := by rw [abs_mul,abs_of_pos hmpos]
      _ = |∫ y in ball c R, u x-u y| := by rw [he]
      _ ≤ _ := by
        have h := norm_integral_le_integral_norm (μ:=volume.restrict (ball c R)) (fun y => u x-u y)
        simpa [Real.norm_eq_abs,abs_sub_comm] using h
  have hcont : Continuous (fun y => |u y-u x|) := (hu.continuous.sub continuous_const).abs
  have hbig := setIntegral_mono_set (continuous_integrableOn_ball hcont x (2*R))
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub)
  let v (y : Plane) := u (y+x)
  have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_id.add contDiff_const)
  have he := integral_abs_diff_center_le hv (by positivity : 0 < 2*R)
  have he' : (∫ y in ball (0:Plane) (2*R), |v y-v 0|) =
      ∫ y in ball x (2*R), |u y-u x| := by
    simpa [v] using integral_ball_translate (fun y => |u y-u x|) x (2*R)
  rw [he'] at he
  have hd : gradientMagnitude v = fun y => gradientMagnitude u (y+x) := by
    funext y
    simp [gradientMagnitude,v,fderiv_comp_add_right]
  rw [hd] at he
  have hK : (∫ y in ball (0:Plane) (2*R), gradientMagnitude u (y+x)*‖y‖⁻¹) =
      ∫ y, inverseDiskKernel (2*R) (x-y)*diskGradient u c (3*R) y := by
    rw [show (fun y => gradientMagnitude u (y+x)*‖y‖⁻¹) =
      fun y => (gradientMagnitude u (y+x))*‖y+x-x‖⁻¹ by funext y; simp,
      integral_ball_translate (fun y => gradientMagnitude u y*‖y-x‖⁻¹),
      ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ ball x (2*R)
    · rw [indicator_of_mem hy]
      unfold inverseDiskKernel diskGradient
      rw [indicator_of_mem (hsub' hy),indicator_of_mem]
      · rw [norm_sub_rev]; ring
      · simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hy
    · rw [indicator_of_notMem hy]
      unfold inverseDiskKernel
      rw [indicator_of_notMem]
      · simp
      · simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hy
  rw [hK] at he
  have hh := (hmean.trans hbig).trans he
  have hh' := (le_div_iff₀ hmpos).2 (by simpa [mul_comm] using hh :
    |u x-diskMean u c R| *m ≤ (2*R)^2/2 *
      ∫ y, inverseDiskKernel (2*R) (x-y) * diskGradient u c (3*R) y)
  rw [hm] at hh'
  convert hh' using 1
  field_simp [surfaceMass_pos.ne',hR.ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
