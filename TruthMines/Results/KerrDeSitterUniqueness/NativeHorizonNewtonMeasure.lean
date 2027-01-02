/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! The actual four-dimensional Newton mass is disintegrated into
its three radial coordinates and its meridional coordinate. Polar
integration uses Euclidean Haar measure, including the square radius
source Jacobian. Nonnegative integration handles singular sources
without any finite-integral hypothesis or hidden diagonal term. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal RealInnerProductSpace
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem radialSplit4_volume :
    MeasurePreserving radialSplit4 (volume:Measure E₄)
      ((volume:Measure E₃).prod (volume:Measure ℝ)):=by
  let h1:=PiLp.volume_preserving_ofLp (Fin 4)
  let h2:=volume_preserving_piFinSuccAbove (fun _ : Fin 4=>ℝ) 3
  let h3:=(MeasurePreserving.id (volume:Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 3))
  let h4:MeasurePreserving Prod.swap ((volume:Measure ℝ).prod (volume:Measure E₃))
      ((volume:Measure E₃).prod (volume:Measure ℝ)):=Measure.measurePreserving_swap
  have H:=h4.comp (h3.comp (h2.comp h1))
  have E:(Prod.swap ∘ Prod.map id (WithLp.toLp 2) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4=>ℝ) 3 ∘ WithLp.ofLp)=radialSplit4:=by
    funext z
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  change MeasurePreserving (Prod.swap ∘ Prod.map id (WithLp.toLp 2) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4=>ℝ) 3 ∘ WithLp.ofLp) _ _ at H
  rwa [E] at H

theorem radialSplit4_norm_sq (z:E₄):‖z‖^2=‖radialProj4 z‖^2+z 3^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,radialNorm4_sq]
  simp [Real.norm_eq_abs,sq_abs]

def newtonFlatPoint (z:E₄):E₂:=microscopicEuclidean (radialPoint4 z)

theorem newtonFlatPoint_measurable:Measurable newtonFlatPoint:=
  microscopicMeasureEquiv.measurable.comp radialPoint4_continuous.measurable

theorem newtonFlatDist_sq (a:E₃)(y r s:ℝ):
    ‖microscopicEuclidean (‖a‖,y)-microscopicEuclidean (r,s)‖^2=
      newtonPlanarSq ‖a‖ r (y-s):=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [microscopicEuclidean,newtonPlanarSq,Real.norm_eq_abs,sq_abs]

theorem newtonFlatPoint_dist_le (z w:E₄):
    dist (newtonFlatPoint z) (newtonFlatPoint w)≤dist z w:=by
  rw [dist_eq_norm,dist_eq_norm]
  have H:|‖radialProj4 z‖-‖radialProj4 w‖|≤‖radialProj4 (z-w)‖:=by
    rw [map_sub]
    exact abs_norm_sub_norm_le _ _
  have E:‖newtonFlatPoint z-newtonFlatPoint w‖^2=
      newtonPlanarSq ‖radialProj4 z‖ ‖radialProj4 w‖ (z 3-w 3):=
    newtonFlatDist_sq (radialProj4 z) (z 3) ‖radialProj4 w‖ (w 3)
  have J:=radialSplit4_norm_sq (z-w)
  change ‖z-w‖^2=‖radialProj4 (z-w)‖^2+(z 3-w 3)^2 at J
  unfold newtonPlanarSq at E
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg (norm_nonneg (radialProj4 (z-w)))
    (abs_nonneg (‖radialProj4 z‖-‖radialProj4 w‖))),
    sq_abs (‖radialProj4 z‖-‖radialProj4 w‖),
    norm_nonneg (newtonFlatPoint z-newtonFlatPoint w),norm_nonneg (z-w)]

/-- Tonelli polar integration in the real three radial dimensions. -/
private theorem newton_lintegral_polar3 {f:E₃→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x)=∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2)*
      (∫⁻ w:UnitSphere 3,f (r•(w:E₃)) ∂surfaceMeasure 3):=by
  let e:=homeomorphUnitSphereProd E₃
  let F:=fun p:UnitSphere 3×Ioi (0:ℝ)=>f (e.symm p).val
  have hF:Measurable F:=by unfold F;fun_prop
  have he:MeasurePreserving e ((volume:Measure E₃).comap Subtype.val)
      ((surfaceMeasure 3).prod (Measure.volumeIoiPow 2)):=
    (by simpa using (volume:Measure E₃).measurePreserving_homeomorphUnitSphereProd)
  calc
    _=∫⁻ x:({(0:E₃)}ᶜ:Set E₃),f x.val ∂volume.comap Subtype.val:=by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻ p,F p ∂(surfaceMeasure 3).prod (Measure.volumeIoiPow 2):=by
        rw [←he.lintegral_comp hF]
        apply lintegral_congr
        intro x
        change f x.val=f (e.symm (e x)).val
        rw [e.symm_apply_apply]
    _=∫⁻ r:Ioi (0:ℝ),(∫⁻ w:UnitSphere 3,f ((r:ℝ)•(w:E₃)) ∂surfaceMeasure 3)
        ∂Measure.volumeIoiPow 2:=by
        rw [lintegral_prod_symm _ hF.aemeasurable]
        rfl
    _=_:=by
      have hG:Measurable (fun p:Ioi (0:ℝ)×UnitSphere 3=>f ((p.1:ℝ)•(p.2:E₃))):=
        hf.comp (((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd)).measurable)
      have hm:Measurable (fun r:Ioi (0:ℝ)=>
          ∫⁻ w:UnitSphere 3,f ((r:ℝ)•(w:E₃)) ∂surfaceMeasure 3):=
        hG.lintegral_prod_right'
      rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
      change (∫⁻ r:Ioi (0:ℝ),(fun s:ℝ=>ENNReal.ofReal (s^2)*
        (∫⁻ w:UnitSphere 3,f (s•(w:E₃)) ∂surfaceMeasure 3)) r.val ∂volume.comap Subtype.val)=_
      exact lintegral_subtype_comap (μ:=volume) (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)
        (fun s:ℝ=>ENNReal.ofReal (s^2)*(∫⁻ w:UnitSphere 3,f (s•(w:E₃)) ∂surfaceMeasure 3))

private theorem newtonAngular_enn_eq {a:E₃}{r b:ℝ}(hr:0≤r)
    (hd:0<newtonPlanarSq ‖a‖ r b):
    ENNReal.ofReal (r^2)*(∫⁻ w:UnitSphere 3,
      ENNReal.ofReal ((‖a-r•(w:E₃)‖^2+b^2)⁻¹) ∂surfaceMeasure 3)
       =ENNReal.ofReal (newtonSphere a r b):=by
  let f:=fun w:UnitSphere 3=>(‖a-r•(w:E₃)‖^2+b^2)⁻¹
  have hn(w:UnitSphere 3):‖(w:E₃)‖=1:=by
    simpa only [mem_sphere,dist_zero_right] using w.property
  have hden(w:UnitSphere 3):0<‖a-r•(w:E₃)‖^2+b^2:=by
    have H:=abs_norm_sub_norm_le a (r•(w:E₃))
    rw [norm_smul,hn,Real.norm_eq_abs,abs_of_nonneg hr,mul_one] at H
    unfold newtonPlanarSq at hd
    nlinarith [mul_nonneg (sub_nonneg.mpr H)
      (add_nonneg (norm_nonneg (a-r•(w:E₃))) (abs_nonneg (‖a‖-r))),
      sq_abs (‖a‖-r)]
  have hc:Continuous f:=(show Continuous (fun w:UnitSphere 3=>‖a-r•(w:E₃)‖^2+b^2) by fun_prop).inv₀
    (fun w=>(hden w).ne')
  have hi:Integrable f (surfaceMeasure 3):=hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnon:∀w,0≤f w:=fun w=>inv_nonneg.mpr (hden w).le
  change ENNReal.ofReal (r^2)*(∫⁻ w,ENNReal.ofReal (f w) ∂surfaceMeasure 3)=_
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnon),←ENNReal.ofReal_mul (sq_nonneg r)]
  rfl

/-- The exact local Newton mass is bounded by integration of the true
two-dimensional logarithmic kernel. The possible coincident radial
fiber occurs on a single meridional coordinate and is discarded only
using its actual Lebesgue nullity. -/
theorem horizonNewton_lintegral_le_log (z:E₄)(f:E₂→ℝ)
    (hf:Measurable f)(hn:∀x,0≤f x){ε R:ℝ}
    (hε:0<ε)(hR:‖radialProj4 z‖+ε≤R):
    (∫⁻ w in ball z ε, ENNReal.ofReal ((‖z-w‖^2)⁻¹*f (newtonFlatPoint w)))≤
      ∫⁻ x in ball (newtonFlatPoint z) ε,
        ENNReal.ofReal (newtonLogConstant R*newtonLogSq (‖newtonFlatPoint z-x‖^2)*f x):=by
  let a:=radialProj4 z
  let y:=z 3
  let c:=newtonFlatPoint z
  let G: E₂→ℝ:=(ball c ε).indicator f
  have Gm:Measurable G:=hf.indicator measurableSet_ball
  have Gn(x:E₂):0≤G x:=by
    by_cases hx:x∈ball c ε
    · change 0≤(ball c ε).indicator f x
      rw [indicator_of_mem hx]
      exact hn x
    · simp [G,indicator_of_notMem hx]
  let F:=fun p:E₃×ℝ=>ENNReal.ofReal ((‖a-p.1‖^2+(y-p.2)^2)⁻¹*
    G (microscopicEuclidean (‖p.1‖,p.2)))
  have Fm:Measurable F:=by
    unfold F
    exact ENNReal.measurable_ofReal.comp (by
      apply Measurable.mul (by fun_prop)
      exact Gm.comp (microscopicMeasureEquiv.measurable.comp
        ((continuous_fst.norm.prodMk continuous_snd).measurable)))
  have upper:(∫⁻ w in ball z ε,ENNReal.ofReal ((‖z-w‖^2)⁻¹*f (newtonFlatPoint w)))≤
      ∫⁻ w,F (radialSplit4 w):=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_mono
    intro w
    have E:‖z-w‖^2=‖a-radialProj4 w‖^2+(y-w 3)^2:=by
      rw [radialSplit4_norm_sq,map_sub]
      rfl
    by_cases hw:w∈ball z ε
    · have hx:newtonFlatPoint w∈ball c ε:=by
        have J:=newtonFlatPoint_dist_le w z
        exact lt_of_le_of_lt J hw
      rw [indicator_of_mem hw]
      change ENNReal.ofReal ((‖z-w‖^2)⁻¹*f (newtonFlatPoint w))≤
        ENNReal.ofReal ((‖a-radialProj4 w‖^2+(y-w 3)^2)⁻¹*G (newtonFlatPoint w))
      rw [E,show G (newtonFlatPoint w)=f (newtonFlatPoint w) from indicator_of_mem hx _]
    · rw [indicator_of_notMem hw];exact bot_le
  apply upper.trans
  rw [radialSplit4_volume.lintegral_comp Fm,lintegral_prod_symm _ Fm.aemeasurable]
  let K:=fun x:E₂=>ENNReal.ofReal (newtonLogConstant R*newtonLogSq (‖c-x‖^2)*G x)
  have Km:Measurable K:=by
    unfold K
    exact ENNReal.measurable_ofReal.comp (Measurable.mul (by unfold newtonLogSq;fun_prop) Gm)
  let P:=fun p:ℝ×ℝ=>K (microscopicMeasureEquiv p)
  have Pm:Measurable P:=Km.comp microscopicMeasureEquiv.measurable
  have fin:(∫⁻ s,∫⁻ r,P (r,s))=
      ∫⁻ x in ball c ε,ENNReal.ofReal (newtonLogConstant R*newtonLogSq (‖c-x‖^2)*f x):=by
    rw [←lintegral_prod_symm _ Pm.aemeasurable,←Measure.volume_eq_prod]
    change (∫⁻ p,K (microscopicMeasureEquiv p))=_
    rw [microscopicMeasureEquiv_preserving.lintegral_comp Km]
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro x
    by_cases hx:x∈ball c ε
    · rw [indicator_of_mem hx];simp [K,G,indicator_of_mem hx]
    · rw [indicator_of_notMem hx];simp [K,G,indicator_of_notMem hx]
  rw [←fin]
  apply lintegral_mono_ae
  filter_upwards [(volume:Measure ℝ).ae_ne y] with s hsy
  have hp3:=newton_lintegral_polar3 (f:=fun w=>F (w,s)) (Fm.comp measurable_prodMk_right)
  rw [hp3]
  have Hle:(∫⁻ r in Ioi (0:ℝ),P (r,s))≤∫⁻ r,P (r,s):=lintegral_mono' Measure.restrict_le_self le_rfl
  apply le_trans _ Hle
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0:0<r:=hr
  let x:=microscopicEuclidean (r,s)
  have hd:0<newtonPlanarSq ‖a‖ r (y-s):=by
    unfold newtonPlanarSq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hsy.symm))
  have E(w:UnitSphere 3):‖r•(w:E₃)‖=r:=by
    have hw:‖(w:E₃)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
    rw [norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos hr0]
  have I:(∫⁻ w:UnitSphere 3,F (r•(w:E₃),s) ∂surfaceMeasure 3)=
      ENNReal.ofReal (G x)*(∫⁻ w:UnitSphere 3,
        ENNReal.ofReal ((‖a-r•(w:E₃)‖^2+(y-s)^2)⁻¹) ∂surfaceMeasure 3):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro w
    unfold F
    rw [E,mul_comm,←ENNReal.ofReal_mul (Gn x)]
  rw [I,mul_left_comm,newtonAngular_enn_eq hr0.le hd]
  rw [←ENNReal.ofReal_mul (Gn x)]
  change ENNReal.ofReal (G x*newtonSphere a r (y-s))≤
    ENNReal.ofReal (newtonLogConstant R*newtonLogSq (‖c-x‖^2)*G x)
  apply ENNReal.ofReal_le_ofReal
  by_cases hx:x∈ball c ε
  · have hc0:‖c-x‖^2=newtonPlanarSq ‖a‖ r (y-s):=newtonFlatDist_sq a y r s
    have hxr:|r-‖a‖|≤‖x-c‖:=by
      have H:=TruthMines.Core.Geometry.SphericalRotationalAverage.abs_coord_le_norm (x-c) 0
      exact H
    have hrR:r≤R:=by
      have hdist:‖x-c‖<ε:=by simpa [mem_ball,dist_eq_norm] using hx
      linarith [(le_abs_self (r-‖a‖)).trans hxr]
    rw [hc0,mul_comm (G x)]
    exact mul_le_mul_of_nonneg_right (newtonSphere_le_log (show ‖a‖≤R by linarith) hr0.le hrR hd) (Gn x)
  · simp [G,indicator_of_notMem hx]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
