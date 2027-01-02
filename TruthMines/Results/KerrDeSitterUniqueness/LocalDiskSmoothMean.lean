/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSuperharmonic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Genuine normalized smooth radial disk means

The kernel is explicitly radial, nonnegative, smooth, supported in the
disk of radius R, and normalized to integral one. Integrating the actual
planar Green identity against this radial kernel gives the nonnegative
mean defect of a superharmonic function and bounds it by the positive
logarithmic potential of its actual Laplacian source.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

def radialMeanRaw (R : ℝ) (x : Plane) : ℝ :=
  Real.smoothTransition (1-‖x‖^2/R^2)

def radialMeanMass (R : ℝ) : ℝ := ∫ x, radialMeanRaw R x

def radialMeanProfile (R t : ℝ) : ℝ :=
  Real.smoothTransition (1-t^2/R^2)/radialMeanMass R

def radialMeanKernel (R : ℝ) (x : Plane) : ℝ :=
  radialMeanRaw R x/radialMeanMass R

def radialSmoothMean (R : ℝ) (q : Plane → ℝ) (z : Plane) : ℝ :=
  ∫ y, q (z-y)*radialMeanKernel R y

theorem radialMeanRaw_smooth (R : ℝ) : ContDiff ℝ ∞ (radialMeanRaw R) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem radialMeanRaw_nonneg (R : ℝ) (x : Plane) : 0 ≤ radialMeanRaw R x :=
  Real.smoothTransition.nonneg _

theorem radialMeanRaw_pos {R : ℝ} (hR : 0<R) {x : Plane} (hx : x∈ball 0 R) :
    0<radialMeanRaw R x := by
  unfold radialMeanRaw
  apply Real.smoothTransition.pos_of_pos
  have h : ‖x‖^2<R^2 := by nlinarith [mul_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx)) (add_pos_of_nonneg_of_pos (norm_nonneg x) hR)]
  exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos hR)).2 h)

theorem radialMeanRaw_zero {R : ℝ} (hR : 0<R) {x : Plane} (hx : x∉ball 0 R) :
    radialMeanRaw R x = 0 := by
  unfold radialMeanRaw
  apply Real.smoothTransition.zero_of_nonpos
  have h := pow_le_pow_left₀ (by linarith : 0≤R)
    (le_of_not_gt (fun h : ‖x‖<R => hx (mem_ball_zero_iff.mpr h))) 2
  exact sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hR)).2 h)

theorem radialMeanRaw_compact {R : ℝ} (hR : 0<R) : HasCompactSupport (radialMeanRaw R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) R)
    (fun x hx => ball_subset_closedBall (by by_contra hn; exact hx (radialMeanRaw_zero hR hn)))

theorem radialMeanRaw_integrable {R : ℝ} (hR : 0<R) : Integrable (radialMeanRaw R) :=
  (radialMeanRaw_smooth R).continuous.integrable_of_hasCompactSupport (radialMeanRaw_compact hR)

theorem radialMeanMass_pos {R : ℝ} (hR : 0<R) : 0<radialMeanMass R := by
  unfold radialMeanMass
  apply (integral_pos_iff_support_of_nonneg (radialMeanRaw_nonneg R) (radialMeanRaw_integrable hR)).mpr
  have hsub : ball (0:Plane) R ⊆ Function.support (radialMeanRaw R) :=
    fun x hx => (radialMeanRaw_pos hR hx).ne'
  exact (measure_ball_pos volume _ hR).trans_le (measure_mono hsub)

theorem radialMeanKernel_smooth (R : ℝ) : ContDiff ℝ ∞ (radialMeanKernel R) :=
  (radialMeanRaw_smooth R).div_const _

theorem radialMeanKernel_nonneg {R : ℝ} (hR : 0<R) (x : Plane) :
    0 ≤ radialMeanKernel R x := div_nonneg (radialMeanRaw_nonneg R x) (radialMeanMass_pos hR).le

theorem radialMeanKernel_zero {R : ℝ} (hR : 0<R) {x : Plane} (hx : x∉ball 0 R) :
    radialMeanKernel R x=0 := by simp [radialMeanKernel,radialMeanRaw_zero hR hx]

theorem radialMeanKernel_compact {R : ℝ} (hR : 0<R) : HasCompactSupport (radialMeanKernel R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) R)
    (fun x hx => ball_subset_closedBall (by by_contra hn; exact hx (radialMeanKernel_zero hR hn)))

theorem radialMeanKernel_integrable {R : ℝ} (hR : 0<R) : Integrable (radialMeanKernel R) :=
  (radialMeanKernel_smooth R).continuous.integrable_of_hasCompactSupport (radialMeanKernel_compact hR)

theorem radialMeanKernel_integral {R : ℝ} (hR : 0<R) :
    (∫ x, radialMeanKernel R x) = 1 := by
  unfold radialMeanKernel
  rw [integral_div]
  exact div_self (radialMeanMass_pos hR).ne'

theorem radialMeanKernel_even (R : ℝ) (x : Plane) :
    radialMeanKernel R (-x) = radialMeanKernel R x := by simp [radialMeanKernel,radialMeanRaw]

theorem radialMeanKernel_radial (R : ℝ) (x : Plane) :
    radialMeanKernel R x = radialMeanProfile R ‖x‖ := rfl

theorem radialMeanProfile_nonneg {R : ℝ} (hR : 0<R) (t : ℝ) :
    0≤radialMeanProfile R t :=
  div_nonneg (Real.smoothTransition.nonneg _) (radialMeanMass_pos hR).le

theorem radialMeanProfile_continuous (R : ℝ) : Continuous (radialMeanProfile R) := by
  unfold radialMeanProfile
  exact (Real.smoothTransition.continuous.comp
    (continuous_const.sub ((continuous_id.pow 2).div_const _))).div_const _

theorem radialMeanKernel_sphere {R t : ℝ} (ht : 0≤t) (w : UnitSphere 2) :
    radialMeanKernel R (t • (w:Plane)) = radialMeanProfile R t := by
  rw [radialMeanKernel_radial,norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_nonneg ht,mul_one]

theorem radialMeanKernel_product_integrable {R : ℝ} (hR : 0<R) {f : Plane → ℝ}
    (hf : Continuous f) : Integrable (fun y => f y*radialMeanKernel R y) :=
  (hf.mul (radialMeanKernel_smooth R).continuous).integrable_of_hasCompactSupport
    ((radialMeanKernel_compact hR).mul_left)

theorem radialMeanKernel_product_integral_ball {R : ℝ} (hR : 0<R) (f : Plane → ℝ) :
    (∫ y, f y*radialMeanKernel R y) = ∫ y in ball (0:Plane) R, f y*radialMeanKernel R y := by
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y∈ball (0:Plane) R
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy,radialMeanKernel_zero hR hy,mul_zero]

theorem radialMeanKernel_radial_integral {R : ℝ} (hR : 0<R) {f : Plane → ℝ}
    (hf : Continuous f) :
    (∫ y, f y*radialMeanKernel R y) =
      ∫ t in 0..R, t*radialMeanProfile R t*sphereIntegral f t := by
  have hc : Continuous (fun y => f y*radialMeanKernel R y) := hf.mul (radialMeanKernel_smooth R).continuous
  rw [radialMeanKernel_product_integral_ball hR f,
    integral_ball_eq_interval (n:=2) (by decide) hc hR.le,
    intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_of_le hR.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have he : sphereIntegral (fun y => f y*radialMeanKernel R y) t =
      sphereIntegral f t * radialMeanProfile R t := by
    unfold sphereIntegral
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with w
    rw [radialMeanKernel_sphere ht.1.le]
  simp [sphereSurfaceIntegral,he]
  ring

theorem sphereIntegral_const (a t : ℝ) :
    sphereIntegral (fun _ : Plane => a) t = surfaceMass*a := by
  simp [sphereIntegral,surfaceMass,smul_eq_mul]

theorem radialMeanProfile_normalization {R : ℝ} (hR : 0<R) :
    (∫ t in 0..R, t*radialMeanProfile R t) * surfaceMass = 1 := by
  have he := radialMeanKernel_radial_integral hR (f:=fun _ : Plane => (1:ℝ)) continuous_const
  simp only [one_mul,radialMeanKernel_integral hR,sphereIntegral_const,mul_one,intervalIntegral.integral_mul_const] at he
  exact he.symm

theorem radialSmoothMean_plus (R : ℝ) (q : Plane → ℝ) (z : Plane) :
    radialSmoothMean R q z = ∫ y, q (y+z)*radialMeanKernel R y := by
  have h := (Measure.measurePreserving_neg (volume:Measure Plane)).integral_comp
    (Homeomorph.neg Plane).measurableEmbedding (fun y => q (z-y)*radialMeanKernel R y)
  simpa [radialSmoothMean,radialMeanKernel_even,add_comm] using h.symm

theorem radialSmoothMean_continuous {R : ℝ} (hR : 0<R) {q : Plane → ℝ} (hq : Continuous q) :
    Continuous (radialSmoothMean R q) := by
  unfold radialSmoothMean
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k:=closedBall (0:Plane) R) (isCompact_closedBall _ _)
  · exact ((hq.comp (continuous_fst.sub continuous_snd)).mul
      ((radialMeanKernel_smooth R).continuous.comp continuous_snd)).continuousOn
  · intro x y _ hy
    have hn : y∉ball (0:Plane) R := fun h => hy (ball_subset_closedBall h)
    simp [radialMeanKernel_zero hR hn]

/-- Green identity integrated against the bona fide smooth probability
kernel, in radius coordinates. -/
theorem radialSmoothMean_defect_integral {q : Plane → ℝ} (hq : Continuous q)
    {R : ℝ} (hR : 0<R) (z : Plane) :
    q z-radialSmoothMean R q z =
      ∫ t in 0..R, t*radialMeanProfile R t*
        (surfaceMass*q z-sphereIntegral (fun y => q (y+z)) t) := by
  rw [radialSmoothMean_plus]
  have hq' : Continuous (fun y => q (y+z)) := hq.comp (continuous_id.add continuous_const)
  have hi := radialMeanKernel_product_integrable hR hq'
  have he : (∫ y, (q z-q (y+z))*radialMeanKernel R y) =
      q z-(∫ y, q (y+z)*radialMeanKernel R y) := by
    simp_rw [sub_mul]
    rw [integral_sub ((radialMeanKernel_integrable hR).const_mul _) hi,integral_const_mul,
      radialMeanKernel_integral hR,mul_one]
  have hc' : Continuous (fun y => q z-q (y+z)) := continuous_const.sub hq'
  rw [← he,radialMeanKernel_radial_integral hR hc']
  apply intervalIntegral.integral_congr
  intro t _
  have hh : sphereIntegral (fun y => q z-q (y+z)) t =
      surfaceMass*q z-sphereIntegral (fun y => q (y+z)) t := by
    unfold sphereIntegral
    have hc : Continuous (fun w : UnitSphere 2 => q (t • (w:Plane)+z)) := by fun_prop
    rw [integral_sub (integrable_const _) (sphere_integrable hc)]
    simp [surfaceMass,smul_eq_mul]
  change t*radialMeanProfile R t*sphereIntegral (fun y => q z-q (y+z)) t = _
  rw [hh]

/-- Positive mean defect and its native logarithmic upper bound, at a
center in the actual superharmonic range. -/
theorem radialSmoothMean_pointwise_global {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hR : 0<R) (z : Plane)
    (hneg : ∀ y ∈ ball z R, Laplacian.laplacian q y ≤ 0) :
    0 ≤ q z-radialSmoothMean R q z ∧
    q z-radialSmoothMean R q z ≤
      (∫ y in ball z R, (-Laplacian.laplacian q y)*diskLog R (y-z))/surfaceMass := by
  let u (y : Plane) := q (y+z)
  let H := ∫ y in ball (0:Plane) R, |Laplacian.laplacian u y| *diskLog R y
  have hu : ContDiff ℝ ∞ u := hq.comp (contDiff_id.add contDiff_const)
  have hu0 : u 0=q z := by simp [u]
  have hpt (t : ℝ) (ht : t∈Ioo 0 R) :
      0≤surfaceMass*q z-sphereIntegral u t ∧ surfaceMass*q z-sphereIntegral u t≤H := by
    have he := sphereIntegral_sub_center_eq_log hu ht.1
    rw [hu0] at he
    have hsrc : (∫ y in ball (0:Plane) t, Laplacian.laplacian u y*diskLog t y) ≤ 0 := by
      apply setIntegral_nonpos measurableSet_ball
      intro y hy
      have hy' : y+z ∈ ball z R := by
        have hh := ball_subset_ball ht.2.le hy
        simpa [mem_ball,dist_eq_norm] using hh
      have hl := laplacian_translate q z y
      change Laplacian.laplacian u y*diskLog t y ≤ 0
      rw [show Laplacian.laplacian u y=Laplacian.laplacian q (y+z) from hl]
      exact mul_nonpos_of_nonpos_of_nonneg (hneg _ hy') (diskLog_nonneg ht.1 hy)
    have hb := diskLog_integral_abs_le (laplacian_continuous hu) ht.1 ht.2.le
    rw [abs_of_nonpos hsrc] at hb
    exact ⟨by linarith,by linarith⟩
  rw [radialSmoothMean_defect_integral hq.continuous hR z]
  change 0 ≤ (∫ t in 0..R, t*radialMeanProfile R t*(surfaceMass*q z-sphereIntegral u t)) ∧
    (∫ t in 0..R, t*radialMeanProfile R t*(surfaceMass*q z-sphereIntegral u t)) ≤ _
  have hc₁ : Continuous (fun t => t*radialMeanProfile R t) :=
    continuous_id.mul (radialMeanProfile_continuous R)
  have hc₂ : Continuous (fun t => surfaceMass*q z-sphereIntegral u t) :=
    continuous_const.sub (continuous_sphereIntegral hu.continuous)
  have hi : IntervalIntegrable (fun t => t*radialMeanProfile R t*
      (surfaceMass*q z-sphereIntegral u t)) volume 0 R :=
    (hc₁.mul hc₂).intervalIntegrable 0 R
  refine ⟨?_,?_⟩
  · have hz : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 R :=
      continuous_const.intervalIntegrable 0 R
    have hle := intervalIntegral.integral_mono_on_of_le_Ioo hR.le hz hi
      (fun t ht => mul_nonneg (mul_nonneg ht.1.le (radialMeanProfile_nonneg hR t)) (hpt t ht).1)
    simpa using hle
  · have hle := intervalIntegral.integral_mono_on_of_le_Ioo hR.le hi
      ((hc₁.mul (continuous_const (y:=H))).intervalIntegrable 0 R)
      (fun t ht => mul_le_mul_of_nonneg_left (hpt t ht).2
        (mul_nonneg ht.1.le (radialMeanProfile_nonneg hR t)))
    change _ ≤ ∫ t in 0..R, t*radialMeanProfile R t*H at hle
    rw [intervalIntegral.integral_mul_const] at hle
    have hnorm : (∫ t in 0..R, t*radialMeanProfile R t) = 1/surfaceMass :=
      (eq_div_iff surfaceMass_pos.ne').2 (radialMeanProfile_normalization hR)
    rw [hnorm] at hle
    have hH : H = ∫ y in ball z R, (-Laplacian.laplacian q y)*diskLog R (y-z) := by
      unfold H
      simp_rw [show Laplacian.laplacian u = fun y => Laplacian.laplacian q (y+z)
        from funext (laplacian_translate q z)]
      rw [show (fun y => |Laplacian.laplacian q (y+z)| *diskLog R y) =
        fun y => |Laplacian.laplacian q (y+z)| *diskLog R (y+z-z) by funext y; simp,
        integral_ball_translate (fun y => |Laplacian.laplacian q y| *diskLog R (y-z))]
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      change |Laplacian.laplacian q y| *diskLog R (y-z) = _
      rw [abs_of_nonpos (hneg y hy)]
    rw [hH] at hle
    simpa [div_eq_mul_inv,mul_comm] using hle

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
