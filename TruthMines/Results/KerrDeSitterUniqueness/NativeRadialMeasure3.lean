/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialEuclidean
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSuperharmonic
import Mathlib.Tactic

/-! # Actual cylindrical Haar measure for the three-dimensional horizon lift

The Euclidean split is measure preserving, and the radial
projection to the half-disk carries the genuine circular factor
2πr. The radial bound uses this factor, not an unweighted
identification of two- and three-dimensional measures. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem radialSplit_measurePreserving :
    MeasurePreserving radialSplit (volume:Measure E₃)
      ((volume:Measure E₂).prod (volume:Measure ℝ)):=by
  let h1:=PiLp.volume_preserving_ofLp (Fin 3)
  let h2:=volume_preserving_piFinSuccAbove (fun _ : Fin 3=>ℝ) 2
  let h3:=(MeasurePreserving.id (volume:Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  let h4:MeasurePreserving Prod.swap ((volume:Measure ℝ).prod (volume:Measure E₂))
      ((volume:Measure E₂).prod (volume:Measure ℝ)):=Measure.measurePreserving_swap
  have H:=h4.comp (h3.comp (h2.comp h1))
  have E:(Prod.swap ∘ Prod.map id (WithLp.toLp 2) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3=>ℝ) 2 ∘ WithLp.ofLp)=radialSplit:=by
    funext z
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  change MeasurePreserving (Prod.swap ∘ Prod.map id (WithLp.toLp 2) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3=>ℝ) 2 ∘ WithLp.ofLp) _ _ at H
  rwa [E] at H

theorem radialSplit3_norm_sq (z:E₃):‖z‖^2=‖radialProj z‖^2+z 2^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [radialProj_zero,radialProj_one,Real.norm_eq_abs,sq_abs]

def radialFlatPoint3 (z:E₃):E₂:=microscopicEuclidean (radialPoint z)

theorem radialFlatPoint3_norm (z:E₃):‖radialFlatPoint3 z‖=‖z‖:=by
  have H:‖radialFlatPoint3 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,radialSplit3_norm_sq]
    change ‖‖radialProj z‖‖^2+‖z 2‖^2=_
    simp [Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (radialFlatPoint3 z),norm_nonneg z]

theorem radialFlatPoint3_measurable:Measurable radialFlatPoint3:=
  microscopicMeasureEquiv.measurable.comp radialPoint_continuous.measurable

private theorem radial_lintegral_polar2 {f:E₂→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,f x)=∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*
      (∫⁻ w:UnitSphere 2,f (r•(w:E₂)) ∂surfaceMeasure 2):=by
  let e:=homeomorphUnitSphereProd E₂
  let F:=fun p:UnitSphere 2×Ioi (0:ℝ)=>f (e.symm p).val
  have hF:Measurable F:=by unfold F;fun_prop
  have he:MeasurePreserving e ((volume:Measure E₂).comap Subtype.val)
      ((surfaceMeasure 2).prod (Measure.volumeIoiPow 1)):=
    (by simpa using (volume:Measure E₂).measurePreserving_homeomorphUnitSphereProd)
  calc
    _=∫⁻ x:({(0:E₂)}ᶜ:Set E₂),f x.val ∂volume.comap Subtype.val:=by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻ p,F p ∂(surfaceMeasure 2).prod (Measure.volumeIoiPow 1):=by
        rw [←he.lintegral_comp hF]
        apply lintegral_congr
        intro x
        change f x.val=f (e.symm (e x)).val
        rw [e.symm_apply_apply]
    _=∫⁻ r:Ioi (0:ℝ),(∫⁻ w:UnitSphere 2,f ((r:ℝ)•(w:E₂)) ∂surfaceMeasure 2)
        ∂Measure.volumeIoiPow 1:=by
        rw [lintegral_prod_symm _ hF.aemeasurable]
        rfl
    _=_:=by
      have hG:Measurable (fun p:Ioi (0:ℝ)×UnitSphere 2=>f ((p.1:ℝ)•(p.2:E₂))):=
        hf.comp (((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd)).measurable)
      have hm:Measurable (fun r:Ioi (0:ℝ)=>
          ∫⁻ w:UnitSphere 2,f ((r:ℝ)•(w:E₂)) ∂surfaceMeasure 2):=
        hG.lintegral_prod_right'
      rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
      change (∫⁻ r:Ioi (0:ℝ),(fun s:ℝ=>ENNReal.ofReal (s^1)*
        (∫⁻ w:UnitSphere 2,f (s•(w:E₂)) ∂surfaceMeasure 2)) r.val ∂volume.comap Subtype.val)=_
      simp only [pow_one]
      exact lintegral_subtype_comap (μ:=volume) (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)
        (fun s:ℝ=>ENNReal.ofReal s*(∫⁻ w:UnitSphere 2,f (s•(w:E₂)) ∂surfaceMeasure 2))

theorem radialFlatPoint3_lintegral_le {g:E₂→ℝ≥0∞}(hg:Measurable g){R:ℝ}(_hR:0<R):
    (∫⁻ z in ball (0:E₃) R,g (radialFlatPoint3 z))≤
      ENNReal.ofReal (2*Real.pi*R)*(∫⁻ z in ball (0:E₂) R,g z):=by
  let G: E₂→ℝ≥0∞:=(ball (0:E₂) R).indicator g
  have Gm:Measurable G:=hg.indicator measurableSet_ball
  let F:=fun p:E₂×ℝ=>G (microscopicEuclidean (‖p.1‖,p.2))
  have Fm:Measurable F:=Gm.comp (microscopicMeasureEquiv.measurable.comp
    ((continuous_fst.norm.prodMk continuous_snd).measurable))
  have h0:(∫⁻ z in ball (0:E₃) R,g (radialFlatPoint3 z))=∫⁻ z,F (radialSplit z):=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro z
    have he:radialFlatPoint3 z∈ball (0:E₂) R↔z∈ball (0:E₃) R:=by
      simp only [mem_ball,dist_zero_right,radialFlatPoint3_norm]
    by_cases hz:z∈ball (0:E₃) R
    · rw [indicator_of_mem hz]
      exact (indicator_of_mem (he.mpr hz) g).symm
    · rw [indicator_of_notMem hz]
      exact (indicator_of_notMem (fun h=>hz (he.mp h)) g).symm
  rw [h0,radialSplit_measurePreserving.lintegral_comp Fm,lintegral_prod_symm _ Fm.aemeasurable]
  let P:=fun p:ℝ×ℝ=>G (microscopicEuclidean p)
  have Pm:Measurable P:=Gm.comp microscopicMeasureEquiv.measurable
  have hMass:(surfaceMeasure 2) univ=ENNReal.ofReal (2*Real.pi):=by
    rw [←surfaceMass_eq_two_pi]
    unfold surfaceMass Measure.real
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let C:=ENNReal.ofReal (2*Real.pi*R)
  have hfin:(∫⁻ s,∫⁻ r,P (r,s))=∫⁻ z in ball (0:E₂) R,g z:=by
    rw [←lintegral_prod_symm _ Pm.aemeasurable]
    change (∫⁻ z,G (microscopicMeasureEquiv z))=_
    rw [microscopicMeasureEquiv_preserving.lintegral_comp Gm,lintegral_indicator measurableSet_ball]
  change _≤C*_
  rw [←hfin,←lintegral_const_mul _ (Pm.lintegral_prod_left')]
  apply lintegral_mono
  intro s
  change (∫⁻ w:E₂,F (w,s))≤C*(∫⁻ r:ℝ,P (r,s))
  have hpol:=radial_lintegral_polar2 (f:=fun w=>F (w,s)) (Fm.comp measurable_prodMk_right)
  have hP:Measurable (fun r:ℝ=>P (r,s)):=Pm.comp measurable_prodMk_right
  rw [hpol,←lintegral_const_mul C hP]
  have hle:(∫⁻ r in Ioi (0:ℝ),C*P (r,s))≤∫⁻ r,C*P (r,s):=lintegral_mono' Measure.restrict_le_self le_rfl
  apply le_trans _ hle
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hnorm(w:UnitSphere 2):‖r•(w:E₂)‖=r:=by
    have hw:‖(w:E₂)‖=1:=by simp
    rw [norm_smul,hw,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  have hInner:(∫⁻ w:UnitSphere 2,F (r•(w:E₂),s) ∂surfaceMeasure 2)=
      ENNReal.ofReal (2*Real.pi)*P (r,s):=by
    calc
      _=∫⁻ _w:UnitSphere 2,P (r,s) ∂surfaceMeasure 2:=by
        apply lintegral_congr
        intro w
        simp only [F,P,hnorm]
      _=_:=by rw [lintegral_const,hMass,mul_comm]
  rw [hInner]
  by_cases hrR:r<R
  · unfold C
    rw [ENNReal.ofReal_mul (by positivity : 0≤2*Real.pi)]
    calc
      _=(ENNReal.ofReal (2*Real.pi)*ENNReal.ofReal r)*P (r,s):=by ring
      _≤_:=by gcongr
  · have hz:microscopicEuclidean (r,s)∉ball (0:E₂) R:=by
      intro h
      have hn:=mem_ball_zero_iff.mp h
      have hs:‖microscopicEuclidean (r,s)‖^2=r^2+s^2:=by
        rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
        change ‖r‖^2+‖s‖^2=_
        simp [Real.norm_eq_abs,sq_abs]
      have hc:r≤‖microscopicEuclidean (r,s)‖:=by
        by_contra! H
        have H' := mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg hr (norm_nonneg (microscopicEuclidean (r,s))))
        nlinarith [sq_nonneg s]
      exact hrR (hc.trans_lt hn)
    have hP:P (r,s)=0:=indicator_of_notMem hz _
    rw [hP,mul_zero,mul_zero,mul_zero]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
