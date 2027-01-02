/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityFrequency
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Planar disk Green identity

The circle means use the Euclidean Haar sphere measure. The logarithmic
potential is derived by integrating the native ball divergence theorem,
rather than imposing an abstract inverse of the Laplacian.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def surfaceMass : ℝ := (surfaceMeasure 2).real univ

theorem surfaceMass_pos : 0 < surfaceMass := by
  unfold surfaceMass
  rw [Measure.toSphere_real_apply_univ]
  rw [show Module.finrank ℝ Plane = 2 by simp, Nat.cast_ofNat]
  exact mul_pos (by norm_num) (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne)

def planarGradient (u : Plane → ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => partialDeriv i u x)

theorem planarGradient_smooth {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (planarGradient u) := by
  unfold planarGradient
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
  exact contDiff_pi.mpr fun i => partialDeriv_smooth hu i

theorem partialDeriv_partialDeriv_eq_hessian {u : Plane → ℝ}
    (hu : ContDiff ℝ ∞ u) (i : Fin 2) (x : Plane) :
    partialDeriv i (partialDeriv i u) x =
      iteratedFDeriv ℝ 2 u x ![stdBasis i, stdBasis i] := by
  unfold partialDeriv
  rw [fderiv_clm_apply ((hu.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const (stdBasis i))]
  simpa [bilinearIteratedFDerivTwo] using
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜:=ℝ) u x (stdBasis i) (stdBasis i)

theorem divergence_planarGradient {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Plane) : coordDiv (planarGradient u) x = Laplacian.laplacian u x := by
  rw [coordDiv_eq_sum_partial ((planarGradient_smooth hu).differentiable (by simp) x),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  change partialDeriv i (partialDeriv i u) x = _
  simpa [stdBasis, EuclideanSpace.basisFun_apply] using
    partialDeriv_partialDeriv_eq_hessian hu i x

theorem laplacian_continuous {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (Laplacian.laplacian u) := by
  rw [show Laplacian.laplacian u = fun x => ∑ i : Fin 2, partialDeriv i (partialDeriv i u) x by
    funext x
    rw [← divergence_planarGradient hu x,
      coordDiv_eq_sum_partial ((planarGradient_smooth hu).differentiable (by simp) x)]
    rfl]
  exact continuous_finsetSum _ fun i _ =>
    (partialDeriv_smooth (partialDeriv_smooth hu i) i).continuous

/-- The radial derivative of the true circle integral, from ball flux. -/
theorem sphereIntegral_hasDerivAt_of_pos {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sphereIntegral u)
      ((∫ x in ball (0 : Plane) r, Laplacian.laplacian u x) / r) r := by
  have hd := hasDerivAt_sphereIntegral (hu.of_le (by simp)) r
  have hf := integral_ball_div_eq_flux (n:=2) (by decide) (planarGradient_smooth hu) hr
  simp_rw [show (TruthMines.Core.Topology.BrouwerDegree.divergence
    (planarGradient u) : Plane → ℝ) = Laplacian.laplacian u from
      funext (divergence_planarGradient hu)] at hf
  unfold sphereFlux at hf
  simp only [Nat.reduceSubDiff, pow_one] at hf
  have he : (∫ w : UnitSphere 2, ∑ i : Fin 2,
      planarGradient u (r • (w:Plane)) i * (w:Plane) i ∂surfaceMeasure 2) =
      ∫ w : UnitSphere 2, fderiv ℝ u (r • (w:Plane)) w ∂surfaceMeasure 2 := by
    apply integral_congr_ae
    filter_upwards with w
    rw [directional_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    change partialDeriv i u (r • (w:Plane)) * (w:Plane) i = _
    ring
  rw [he] at hf
  convert hd using 1
  exact (div_eq_iff hr.ne').2 (by linarith [hf])

theorem sphereIntegral_zero (u : Plane → ℝ) :
    sphereIntegral u 0 = surfaceMass * u 0 := by
  simp [sphereIntegral, surfaceMass, smul_eq_mul, mul_comm]

/-- The integrated circle-mean identity, before interchanging the positive
radial and planar integrals. -/
theorem sphereIntegral_sub_center_eq_radial {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0 < R) :
    sphereIntegral u R - surfaceMass * u 0 =
      ∫ r in Ioo (0:ℝ) R, (∫ x in ball (0 : Plane) r, Laplacian.laplacian u x) / r := by
  let g (r : ℝ) := ∫ w : UnitSphere 2,
    fderiv ℝ u (r • (w:Plane)) w ∂surfaceMeasure 2
  have hg : Continuous g := by
    unfold g
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ
    · exact (((hu.continuous_fderiv (by simp)).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
        (continuous_subtype_val.comp continuous_snd)).continuousOn
    · simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_sphereIntegral (hu.of_le (by simp)) r)
    (hg.intervalIntegrable 0 R)
  rw [sphereIntegral_zero] at h
  rw [← h, intervalIntegral.integral_of_le hR.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact (hasDerivAt_sphereIntegral (hu.of_le (by simp)) r).unique
    (sphereIntegral_hasDerivAt_of_pos hu hr.1)

/-- The local inverse-power singularity is integrable in dimension two. -/
theorem integrableOn_norm_rpow {R p : ℝ} (hR : 0 < R) (hp : p < 2) :
    IntegrableOn (fun x : Plane => ‖x‖ ^ (-p)) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure Plane) (f:=fun t : ℝ => t ^ (-p))]
  simp only [show Module.finrank ℝ Plane = 2 by simp, Nat.reduceSubDiff, pow_one, smul_eq_mul]
  have hi : IntegrableOn (fun t : ℝ => t ^ (1-p)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
  apply hi.congr_fun _ measurableSet_Ioo
  intro t ht
  change t ^ (1-p) = t * t ^ (-p)
  rw [show 1-p = 1 + -p by ring, Real.rpow_add ht.1, Real.rpow_one]

/-- Actual Green logarithm on a disk centered at the singularity. -/
def diskLog (R : ℝ) (x : Plane) : ℝ := Real.log (R / ‖x‖)

theorem diskLog_nonneg {R : ℝ} (_hR : 0 < R) {x : Plane} (hx : x ∈ ball 0 R) :
    0 ≤ diskLog R x := by
  by_cases hz : x = 0
  · simp [diskLog,hz]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hz
  apply Real.log_nonneg
  rw [le_div_iff₀ hnorm, one_mul]
  exact (mem_ball_zero_iff.mp hx).le

theorem diskLog_le_inv {R : ℝ} (hR : 0 < R) {x : Plane} (_hx : x ∈ ball 0 R) :
    diskLog R x ≤ R * ‖x‖⁻¹ := by
  by_cases hz : x = 0
  · simp [diskLog,hz]
  have hp := div_pos hR (norm_pos_iff.mpr hz)
  have h := Real.log_le_sub_one_of_pos hp
  simpa [diskLog, div_eq_mul_inv] using h.trans (sub_le_self _ (by norm_num))

theorem diskLog_integrableOn {R : ℝ} (hR : 0 < R) :
    IntegrableOn (diskLog R) (ball 0 R) := by
  have hi := (integrableOn_norm_rpow hR (p:=1) (by norm_num)).const_mul R
  apply hi.mono' (Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  change |diskLog R x| ≤ R * ‖x‖ ^ (-(1:ℝ))
  rw [abs_of_nonneg (diskLog_nonneg hR hx)]
  simpa [Real.rpow_neg (norm_nonneg x), Real.rpow_one] using diskLog_le_inv hR hx

theorem continuous_mul_diskLog_integrableOn {R : ℝ} (hR : 0 < R)
    {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => f x * diskLog R x) (ball 0 R) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hf.continuousOn
  refine ((diskLog_integrableOn hR).const_mul (max C 0)).mono' ?_ ?_
  · exact (hf.measurable.mul (Real.measurable_log.comp
      (measurable_const.div continuous_norm.measurable))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (diskLog_nonneg hR hx)]
    exact mul_le_mul_of_nonneg_right ((hC x (ball_subset_closedBall hx)).trans (le_max_left _ _))
      (diskLog_nonneg hR hx)

private theorem interval_inv_integrable {d R : ℝ} (hd : 0 < d) (_h : d < R) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Ioo d R) := by
  apply (ContinuousOn.integrableOn_compact (K:=Icc d R) isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
  exact continuousOn_id.inv₀ fun t ht => (hd.trans_le ht.1).ne'

private theorem radial_inter {d R : ℝ} (hd : 0 < d) :
    Ioi d ∩ Ioo 0 R = Ioo d R := by
  ext t
  change (d<t ∧ 0<t ∧ t<R) ↔ (d<t ∧ t<R)
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hd.trans h.1,h.2⟩⟩

private theorem radialTail_integrable {d R : ℝ} (hd : 0 < d) (h : d < R) (c : ℝ) :
    IntegrableOn (fun t : ℝ => if d < t then c / t else 0) (Ioo 0 R) := by
  rw [show (fun t : ℝ => if d < t then c / t else 0) =
    (Ioi d).indicator (fun t => c * t⁻¹) by funext t; simp [indicator,div_eq_mul_inv]]
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn, Measure.restrict_restrict measurableSet_Ioi]
  rw [radial_inter hd]
  exact (interval_inv_integrable hd h).const_mul c

private theorem integral_radialTail {d R : ℝ} (hd : 0 < d) (h : d < R) (c : ℝ) :
    (∫ t in Ioo (0:ℝ) R, if d < t then c / t else 0) = c * Real.log (R/d) := by
  rw [show (fun t : ℝ => if d < t then c / t else 0) =
      (Ioi d).indicator (fun t => c * t⁻¹) by funext t; simp [indicator,div_eq_mul_inv],
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  rw [radial_inter hd]
  rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le h.le, integral_inv_of_pos hd (hd.trans h)]

/-- The radial Green potential is exactly the logarithmic Newton potential,
with no positivity hypothesis on the source. -/
theorem radialMass_integral_eq_log {R : ℝ} (hR : 0 < R)
    {f : Plane → ℝ} (hf : Continuous f) :
    (∫ t in Ioo (0:ℝ) R, (∫ x in ball (0:Plane) t, f x) / t) =
      ∫ x in ball (0:Plane) R, f x * diskLog R x := by
  let F (z : Plane × ℝ) := if ‖z.1‖ < z.2 then f z.1 / z.2 else 0
  let μ := (volume : Measure Plane).restrict (ball 0 R)
  let ν := (volume : Measure ℝ).restrict (Ioo 0 R)
  have hF : Measurable F := (hf.measurable.comp measurable_fst |>.div measurable_snd).ite
    (measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_snd) measurable_const
  have hx : ∀ᵐ x ∂μ, x ∈ ball (0:Plane) R ∧ x ≠ 0 := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure Plane)) measurableSet_ball,
      ae_restrict_of_ae ((volume:Measure Plane).ae_ne 0)] with x h₁ h₂
    exact ⟨h₁,h₂⟩
  have hFi : Integrable F (μ.prod ν) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨?_,?_⟩
    · filter_upwards [hx] with x hx'
      exact radialTail_integrable (norm_pos_iff.mpr hx'.2) (mem_ball_zero_iff.mp hx'.1) (f x)
    · have he : (fun x => ∫ t, ‖F (x,t)‖ ∂ν) =ᵐ[μ]
          fun x => |f x| * diskLog R x := by
        filter_upwards [hx] with x hx'
        change (∫ t in Ioo (0:ℝ) R, ‖F (x,t)‖) = _
        rw [show (∫ t in Ioo (0:ℝ) R, ‖F (x,t)‖) =
          ∫ t in Ioo (0:ℝ) R, if ‖x‖ < t then |f x| / t else 0 by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          change ‖(if ‖x‖ < t then f x / t else 0 : ℝ)‖ = _
          by_cases hxt : ‖x‖ < t <;> simp [hxt,Real.norm_eq_abs, abs_of_pos ht.1]]
        exact integral_radialTail (norm_pos_iff.mpr hx'.2) (mem_ball_zero_iff.mp hx'.1) _
      exact (continuous_mul_diskLog_integrableOn hR hf.abs).congr he.symm
  calc
    _ = ∫ t, ∫ x, F (x,t) ∂μ ∂ν := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change (∫ x in ball (0:Plane) t, f x) / t =
        ∫ x in ball (0:Plane) R, F (x,t)
      rw [show (fun x => F (x,t)) = (ball (0:Plane) t).indicator (fun x => f x / t) by
        funext x; simp [F,indicator]]
      rw [integral_indicator measurableSet_ball, Measure.restrict_restrict_of_subset
        (ball_subset_ball ht.2.le), integral_div]
    _ = ∫ x, ∫ t, F (x,t) ∂ν ∂μ := (integral_integral_swap hFi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hx] with x hx'
      change (∫ t in Ioo (0:ℝ) R, if ‖x‖ < t then f x / t else 0) = f x * Real.log (R/‖x‖)
      exact integral_radialTail (norm_pos_iff.mpr hx'.2) (mem_ball_zero_iff.mp hx'.1) _

/-- Actual planar Green formula for a smooth function on a disk. -/
theorem sphereIntegral_sub_center_eq_log {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0 < R) :
    sphereIntegral u R - surfaceMass * u 0 =
      ∫ x in ball (0:Plane) R, Laplacian.laplacian u x * diskLog R x := by
  rw [sphereIntegral_sub_center_eq_radial hu hR, radialMass_integral_eq_log hR (laplacian_continuous hu)]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
