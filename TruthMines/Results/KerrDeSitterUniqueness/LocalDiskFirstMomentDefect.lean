/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Local first-moment defect from the signed Poisson source

Integrating the true first circular moment in radius gives the inverse
distance bound for the difference of a central derivative and its disk
average. The singularity is integrable in dimension two. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem cubicTail_integrable {d r : ℝ} (hd : 0<d) (_hdr : d<r) (a : ℝ) :
    IntegrableOn (fun t : ℝ => if d<t then a/t^3 else 0) (Ioo 0 r) := by
  rw [show (fun t : ℝ => if d<t then a/t^3 else 0) =
    (Ioi d).indicator (fun t => a/t^3) by funext t; simp [indicator]]
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  have E : Ioi d ∩ Ioo 0 r = Ioo d r := by
    ext t
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hd.trans h.1,h.2⟩⟩
  rw [E]
  exact ((continuousOn_const.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero _ (hd.trans_le ht.1).ne')).integrableOn_compact
    (K:=Icc d r) isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem cubicTail_integral {d r : ℝ} (hd : 0<d) (hdr : d<r) (a : ℝ) :
    (∫ t in Ioo (0:ℝ) r, if d<t then a/t^3 else 0) =
      a*((d^2)⁻¹-(r^2)⁻¹)/2 := by
  rw [show (fun t : ℝ => if d<t then a/t^3 else 0) =
    (Ioi d).indicator (fun t => a*t^(-3:ℤ)) by
      funext t; by_cases ht:d<t <;> simp [indicator,ht,div_eq_mul_inv,zpow_neg]]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have E : Ioi d ∩ Ioo 0 r = Ioo d r := by
    ext t
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hd.trans h.1,h.2⟩⟩
  rw [E,integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hdr.le,
    integral_zpow (n:=(-3:ℤ)) (Or.inr ⟨by norm_num,by
      rw [uIcc_of_le hdr.le]; exact fun h : (0:ℝ) ∈ Icc d r => (not_le_of_gt hd) h.1⟩)]
  norm_num [zpow_neg]
  ring

/-- The first moment in radius, with its true integrable source. -/
theorem firstMoment_radius_defect {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (j : Fin 2) {r : ℝ} (hr : 0<r) :
    |(surfaceMass/2)*partialDeriv j u 0 -
      (∫ y in ball (0:Plane) r,partialDeriv j u y)/r^2| ≤
      (1/2)*(∫ y in ball (0:Plane) r,|Laplacian.laplacian u y| *‖y‖⁻¹) := by
  let f : Plane→ℝ := fun y=>y j*Laplacian.laplacian u y
  have hf : Continuous f := (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.mul (laplacian_continuous hu)
  let μ := (volume : Measure Plane).restrict (ball 0 r)
  let ν := (volume : Measure ℝ).restrict (Ioo 0 r)
  let F : Plane×ℝ→ℝ := fun p=>if ‖p.1‖<p.2 then f p.1/p.2^3 else 0
  have hF : Measurable F := ((hf.measurable.comp measurable_fst).div (measurable_snd.pow_const 3)).ite
    (measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_snd) measurable_const
  have hx : ∀ᵐ y ∂μ, y∈ball (0:Plane) r ∧ y≠0 := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball,
      ae_restrict_of_ae ((volume:Measure Plane).ae_ne 0)] with y h1 h2
    exact ⟨h1,h2⟩
  let G : Plane→ℝ := fun y => (1/2)*(|Laplacian.laplacian u y| *‖y‖⁻¹)
  have hG : Integrable G μ :=
    (continuous_mul_invNorm_integrableOn (laplacian_continuous hu).abs hr).const_mul _
  have hG0 (y : Plane) : 0≤G y := by dsimp [G]; positivity
  have htail (y : Plane) (hy : y∈ball (0:Plane) r) (hy0 : y≠0) :
      (∫ t, ‖F (y,t)‖ ∂ν)≤G y := by
    have hd : 0<‖y‖ := norm_pos_iff.mpr hy0
    have hdy := mem_ball_zero_iff.mp hy
    change (∫ t in Ioo (0:ℝ) r,‖F (y,t)‖)≤G y
    rw [show (∫ t in Ioo (0:ℝ) r,‖F (y,t)‖)=
      ∫ t in Ioo (0:ℝ) r,if ‖y‖<t then |f y| /t^3 else 0 by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        by_cases h:‖y‖<t <;> simp [F,h,Real.norm_eq_abs,abs_of_pos ht.1]]
    rw [cubicTail_integral hd hdy]
    have hcoord : |y j| ≤‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
    have hle : |f y| ≤‖y‖*|Laplacian.laplacian u y| := by
      rw [show f y=y j*Laplacian.laplacian u y from rfl,abs_mul]
      exact mul_le_mul_of_nonneg_right hcoord (abs_nonneg _)
    calc
      _ ≤ |f y| *(‖y‖^2)⁻¹/2 := by
        gcongr
        exact sub_le_self _ (inv_nonneg.mpr (sq_nonneg r))
      _ ≤ (‖y‖*|Laplacian.laplacian u y|)*(‖y‖^2)⁻¹/2 := by
        gcongr
      _ = G y := by dsimp [G]; field_simp [hd.ne']
  have hFi : Integrable F (μ.prod ν) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨?_,?_⟩
    · filter_upwards [hx] with y hy
      exact cubicTail_integrable (norm_pos_iff.mpr hy.2) (mem_ball_zero_iff.mp hy.1) (f y)
    · refine hG.mono' hF.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hx] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
      exact htail y hy.1 hy.2
  let F' (t : ℝ) := (∫ y in ball (0:Plane) t,f y)/t^3
  have he (t : ℝ) (ht : t∈Ioo 0 r) : F' t=∫ y,F (y,t) ∂μ := by
    change (∫ y in ball (0:Plane) t,f y)/t^3=∫ y in ball (0:Plane) r,F (y,t)
    rw [show (fun y=>F (y,t))=(ball (0:Plane) t).indicator (fun y=>f y/t^3) by
      funext y; simp [F,indicator],
      integral_indicator measurableSet_ball,Measure.restrict_restrict_of_subset
        (ball_subset_ball ht.2.le),integral_div]
  have hF'i : IntegrableOn F' (Ioo 0 r) :=
    hFi.integral_prod_right.congr (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
      exact (he t ht).symm)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr
    (fun t ht=>normalized_firstMoment_hasDerivAt hu j ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).2 hF'i)
    (normalized_firstMoment_tendsto hu j)
    ((normalized_firstMoment_hasDerivAt hu j hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [sphere_coord_mul_eq_integral_partial hu j hr] at hFTC
  change (∫ t in 0..r,F' t)=(∫ y in ball (0:Plane) r,partialDeriv j u y)/r^2-
    (surfaceMass/2)*partialDeriv j u 0 at hFTC
  rw [abs_sub_comm,←hFTC,intervalIntegral.integral_of_le hr.le,←setIntegral_congr_set Ioo_ae_eq_Ioc]
  change |∫ t,F' t ∂ν| ≤_
  rw [show (∫ t,F' t ∂ν)=∫ t,∫ y,F (y,t) ∂μ ∂ν by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    exact he t ht,
    ← integral_integral_swap hFi]
  calc
    _ ≤ ∫ y,‖∫ t,F (y,t) ∂ν‖ ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) (fun y=>∫ t,F (y,t) ∂ν)
    _ ≤ ∫ y,G y ∂μ := by
      apply integral_mono_ae hFi.integral_prod_left.norm hG
      filter_upwards [hx] with y hy
      exact (norm_integral_le_integral_norm (μ:=ν) (fun t=>F (y,t))).trans (htail y hy.1 hy.2)
    _ = _ := by simp [G,μ,integral_const_mul]

theorem partial_diskMean_defect_origin {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (j : Fin 2) {r : ℝ} (hr : 0<r) :
    |partialDeriv j u 0-diskMean (partialDeriv j u) 0 r| ≤
      (∫ y in ball (0:Plane) r,|Laplacian.laplacian u y| *‖y‖⁻¹)/surfaceMass := by
  have H := firstMoment_radius_defect hu j hr
  unfold diskMean
  rw [diskVolume_real _ hr.le]
  have hC : 0<surfaceMass/2 := div_pos surfaceMass_pos (by norm_num)
  apply (mul_le_mul_iff_of_pos_left hC).mp
  have E : surfaceMass/2*|partialDeriv j u 0-
      (∫ y in ball (0:Plane) r,partialDeriv j u y)/(surfaceMass/2*r^2)| =
      |surfaceMass/2*partialDeriv j u 0-(∫ y in ball (0:Plane) r,partialDeriv j u y)/r^2| := by
    calc
      _ = |surfaceMass/2*(partialDeriv j u 0-
          (∫ y in ball (0:Plane) r,partialDeriv j u y)/(surfaceMass/2*r^2))| := by
          rw [abs_mul,abs_of_pos hC]
      _ = _ := by congr 1; field_simp [surfaceMass_pos.ne',hr.ne']
  rw [E]
  convert H using 1
  field_simp [surfaceMass_pos.ne']

theorem partial_diskMean_defect {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (j : Fin 2) {r : ℝ} (hr : 0<r) (x : Plane) :
    |partialDeriv j u x-diskMean (partialDeriv j u) x r| ≤
      (∫ y in ball (0:Plane) r,|Laplacian.laplacian u (y+x)| *‖y‖⁻¹)/surfaceMass := by
  let v (y:Plane):=u (y+x)
  have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_id.add contDiff_const)
  have H := partial_diskMean_defect_origin hv j hr
  have hd : partialDeriv j v=fun y=>partialDeriv j u (y+x) := by
    funext y
    unfold partialDeriv
    rw [show fderiv ℝ v y=fderiv ℝ u (y+x) from fderiv_comp_add_right (f:=u) (x:=y) x]
  rw [hd,show Laplacian.laplacian v=fun y=>Laplacian.laplacian u (y+x) from
    funext (laplacian_translate u x)] at H
  rw [diskMean,integral_ball_translate (partialDeriv j u),diskVolume_real _ hr.le,
    ←diskVolume_real x hr.le,←diskMean] at H
  simpa using H

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
