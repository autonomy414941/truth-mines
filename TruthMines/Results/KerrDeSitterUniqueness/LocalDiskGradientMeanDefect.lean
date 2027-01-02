/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskFirstMomentDefect
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskMollifiedCompactness
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Approximation of the actual gradient by smooth radial means

Integration by parts in radius expresses the smooth radial mean as
a positive mixture of ball averages. The first-moment defect then
controls the L¹ error by the actual signed Laplacian mass times the
smoothing radius, using the integrable inverse-distance kernel. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem radialMeanProfile_smooth (r : ℝ) : ContDiff ℝ ∞ (radialMeanProfile r) :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.pow 2).div_const _))).div_const _

private theorem radialMeanProfile_deriv_nonpos {r t : ℝ} (hr : 0<r) (ht : 0<t) :
    deriv (radialMeanProfile r) t≤0 := by
  have hanti : AntitoneOn (radialMeanProfile r) (Ioi 0) := by
    intro x hx y _ hy
    unfold radialMeanProfile
    apply div_le_div_of_nonneg_right _ (radialMeanMass_pos hr).le
    apply Real.smoothTransition.monotone
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hy 2) (sq_nonneg r)
  rw [←derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht)]
  exact hanti.derivWithin_nonpos

private theorem radialMeanProfile_endpoint {r : ℝ} (hr : 0<r) :
    radialMeanProfile r r=0 := by
  unfold radialMeanProfile
  rw [div_self (pow_ne_zero _ hr.ne'),sub_self,Real.smoothTransition.zero,zero_div]

/-- Exact positive mixture identity for the radial kernel, after one
integration by parts. Here the disk integrals are genuine Lebesgue integrals. -/
theorem radialSmoothMean_ball_mixture {d : Plane→ℝ} (hd : Continuous d)
    {r : ℝ} (hr : 0<r) (x : Plane) :
    d x-radialSmoothMean r d x =
      ∫ t in 0..r, (-deriv (radialMeanProfile r) t)*
        ((surfaceMass/2)*t^2*d x-(∫ y in ball x t,d y)) := by
  let g (t : ℝ) := t*(surfaceMass*d x-sphereIntegral (fun y=>d (y+x)) t)
  let G (t : ℝ) := ∫ s in 0..t,g s
  have hg : Continuous g := continuous_id.mul (continuous_const.sub
    (continuous_sphereIntegral (hd.comp (continuous_id.add continuous_const))))
  have hGd (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun t=>(hGd t).continuousAt
  have hs := radialMeanProfile_smooth r
  have hs' : Continuous (deriv (radialMeanProfile r)) := hs.continuous_deriv (by simp)
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=radialMeanProfile r) (v:=G) (u':=deriv (radialMeanProfile r)) (v':=g)
    (a:=0) (b:=r) hs.continuous.continuousOn hG.continuousOn
    (fun t _=>(hs.differentiable (by simp) t).hasDerivAt)
    (fun t _=>hGd t) (hs'.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hG0 : G 0=0 := by simp [G]
  rw [radialMeanProfile_endpoint hr,hG0,mul_zero,zero_mul,sub_zero,zero_sub,
    ←intervalIntegral.integral_neg] at hI
  rw [radialSmoothMean_defect_integral hd hr x]
  calc
    _ = ∫ t in 0..r,radialMeanProfile r t*g t := by
      apply intervalIntegral.integral_congr
      intro t _
      unfold g
      ring
    _ = ∫ t in 0..r,-(deriv (radialMeanProfile r) t*G t) := hI
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0≤t := (by rwa [uIcc_of_le hr.le] at ht : t∈Icc 0 r).1
      have hE : G t=(surfaceMass/2)*t^2*d x-(∫ y in ball x t,d y) := by
        unfold G g
        simp_rw [mul_sub]
        have h1 : Continuous (fun s:ℝ=>s*(surfaceMass*d x)) := continuous_id.mul continuous_const
        have h2 : Continuous (fun s:ℝ=>s*sphereIntegral (fun y=>d (y+x)) s) :=
          continuous_id.mul (continuous_sphereIntegral (hd.comp (continuous_id.add continuous_const)))
        rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
          intervalIntegral.integral_mul_const,show (∫ s in (0:ℝ)..t,s)=t^2/2 by simp]
        have E := integral_ball_eq_interval (n:=2) (f:=fun y=>d (y+x)) (by decide)
          (hd.comp (continuous_id.add continuous_const)) ht0
        rw [integral_ball_translate d] at E
        simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one] at E
        rw [←E]
        ring
      change -(deriv (radialMeanProfile r) t*G t)=_
      rw [hE]
      ring

private theorem radialMeanProfile_mixture_mass {r : ℝ} (hr : 0<r) :
    (∫ t in 0..r,(-deriv (radialMeanProfile r) t)*((surfaceMass/2)*t^2))=1 := by
  let V (t : ℝ):=surfaceMass/2*t^2
  have hV : Continuous V := by fun_prop
  have hVd (t : ℝ) : HasDerivAt V (surfaceMass*t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul (surfaceMass/2) using 1 <;> simp <;> ring
  have hs := radialMeanProfile_smooth r
  have hs' : Continuous (deriv (radialMeanProfile r)) := hs.continuous_deriv (by simp)
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=radialMeanProfile r) (v:=V) (u':=deriv (radialMeanProfile r)) (v':=fun t=>surfaceMass*t)
    (a:=0) (b:=r) hs.continuous.continuousOn hV.continuousOn
    (fun t _=>(hs.differentiable (by simp) t).hasDerivAt)
    (fun t _=>hVd t) (hs'.intervalIntegrable _ _) ((continuous_const.mul continuous_id).intervalIntegrable _ _)
  have hV0 : V 0=0 := by simp [V]
  rw [radialMeanProfile_endpoint hr,hV0,mul_zero,zero_mul,sub_zero,zero_sub,
    ←intervalIntegral.integral_neg] at hI
  have E : (∫ t in 0..r,radialMeanProfile r t*(surfaceMass*t)) = 1 := by
    rw [show (fun t=>radialMeanProfile r t*(surfaceMass*t))=
      fun t=> (t*radialMeanProfile r t)*surfaceMass by funext t; ring,
      intervalIntegral.integral_mul_const,radialMeanProfile_normalization hr]
  rw [←E,hI]
  apply intervalIntegral.integral_congr
  intro t _
  unfold V
  ring

/-- The same first-moment estimate holds for the smooth radial gradient mean. -/
theorem partial_radialMean_defect {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (j : Fin 2) {r : ℝ} (hr : 0<r) (x : Plane) :
    |partialDeriv j u x-radialSmoothMean r (partialDeriv j u) x| ≤
      (∫ y in ball (0:Plane) r,|Laplacian.laplacian u (y+x)| * ‖y‖⁻¹)/surfaceMass := by
  let d := partialDeriv j u
  let B := (∫ y in ball (0:Plane) r,|Laplacian.laplacian u (y+x)| * ‖y‖⁻¹)/surfaceMass
  have hd : Continuous d := (partialDeriv_smooth hu j).continuous
  have hsource : Continuous (fun y=>|Laplacian.laplacian u (y+x)|) :=
    (laplacian_continuous hu).abs.comp (continuous_id.add continuous_const)
  have hI := continuous_mul_invNorm_integrableOn hsource hr
  let V (t : ℝ) := (surfaceMass/2)*t^2
  let G (t : ℝ) := V t*d x-(∫ y in ball x t,d y)
  have hB (t : ℝ) (ht : 0<t) (htr : t≤r) : |G t|≤V t*B := by
    have H := partial_diskMean_defect hu j ht x
    have H' := setIntegral_mono_set hI (Eventually.of_forall fun y=>
      mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
      (Eventually.of_forall (ball_subset_ball htr))
    have h := H.trans (div_le_div_of_nonneg_right H' surfaceMass_pos.le)
    have hV : 0<V t := mul_pos (div_pos surfaceMass_pos (by norm_num)) (sq_pos_of_pos ht)
    unfold diskMean at h
    rw [diskVolume_real _ ht.le] at h
    change |d x-(∫ y in ball x t,d y)/V t|≤B at h
    have E : G t=V t*(d x-(∫ y in ball x t,d y)/V t) := by
      unfold G
      field_simp [hV.ne']
    rw [E,abs_mul,abs_of_pos hV]
    exact mul_le_mul_of_nonneg_left h hV.le
  have hG : ContinuousOn G (Icc 0 r) := by
    have E : EqOn G (fun t=>V t*d x-∫ s in 0..t,s*sphereIntegral (fun y=>d (y+x)) s) (Icc 0 r) := by
      intro t ht
      unfold G
      rw [←integral_ball_translate d x t,integral_ball_eq_interval (n:=2) (f:=fun y=>d (y+x)) (by decide)
        (hd.comp (continuous_id.add continuous_const)) ht.1]
      simp [sphereSurfaceIntegral]
    have hc : Continuous (fun s=>s*sphereIntegral (fun y=>d (y+x)) s) :=
      continuous_id.mul (continuous_sphereIntegral (hd.comp (continuous_id.add continuous_const)))
    have hC : Continuous (fun t=>∫ s in 0..t,s*sphereIntegral (fun y=>d (y+x)) s) :=
      continuous_iff_continuousAt.mpr fun t=>(intervalIntegral.integral_hasDerivAt_right
        (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
    exact (((show Continuous (fun t=>V t*d x) by fun_prop).sub hC).continuousOn.congr E)
  have hdp : Continuous (fun t=>-deriv (radialMeanProfile r) t) :=
    ((radialMeanProfile_smooth r).continuous_deriv (by simp)).neg
  rw [radialSmoothMean_ball_mixture hd hr x]
  change |∫ t in 0..r,(-deriv (radialMeanProfile r) t)*G t|≤B
  have hI' : IntervalIntegrable (fun t=>‖(-deriv (radialMeanProfile r) t)*G t‖) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact (hdp.continuousOn.mul hG).norm
  calc
    _ ≤ ∫ t in 0..r,‖(-deriv (radialMeanProfile r) t)*G t‖ := by
      rw [←Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm hr.le
    _ ≤ ∫ t in 0..r,(-deriv (radialMeanProfile r) t)*V t*B := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hr.le hI'
        ((hdp.mul (show Continuous V by fun_prop)).mul continuous_const |>.intervalIntegrable _ _)
      intro t ht
      have hp : 0≤-deriv (radialMeanProfile r) t := neg_nonneg.mpr (radialMeanProfile_deriv_nonpos hr ht.1)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB t ht.1 ht.2.le) hp
    _ = B := by
      rw [intervalIntegral.integral_mul_const]
      change (∫ t in 0..r,(-deriv (radialMeanProfile r) t)*((surfaceMass/2)*t^2))*B=B
      rw [radialMeanProfile_mixture_mass hr,one_mul]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
