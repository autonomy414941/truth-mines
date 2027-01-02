/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerIndividualFields
import Mathlib.Tactic

/-! Finiteness of the genuine logarithmic-window energy supremum
for each individual smooth background. The constant is not
uniform in the background. This is the starting finiteness
statement of the contradiction normalization, not its conclusion. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem orbD_smoothAt' {f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f p)(i:Fin 2):ContDiffAt ℝ ∞ (orbD i f) p:=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

private theorem conformalLaplacian_continuousAt' (μ:ℝ){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f p):ContinuousAt (conformalLaplacian μ f) p:=
  (continuousAt_const.mul
    (orbD_smoothAt' (orbD_smoothAt' hf 0) 0).continuousAt).add
      (orbD_smoothAt' (orbD_smoothAt' hf 1) 1).continuousAt

private theorem logCornerW_smoothAt_interior (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(η:ℝ){z:OrbitPlane}
    (hp:logCornerMap S.μ left north r0 z∈Exterior):
    ContDiffAt ℝ ∞ (logCornerW S T left north r0 η) z:=by
  let m:=logCornerMap S.μ left north r0
  have hs:Real.sin (m z).2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have E:Real.sin (m z).2^2=(1-relativeAxisSign north*Real.cos (m z).2)*
      (1+relativeAxisSign north*Real.cos (m z).2):=by
    cases north <;> simp [relativeAxisSign] <;> nlinarith [Real.sin_sq_add_cos_sq (m z).2]
  have hd:1+relativeAxisSign north*Real.cos (m z).2≠0:=by
    intro h
    exact (pow_ne_zero 2 hs) (by rw [E,h,mul_zero])
  have bs:=nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S (m z)).ne' hd
  have as:ContDiffAt ℝ ∞ (nativeAxisBasePotential S) (m z):=
    S.a_smooth.contDiffAt.add ((U_smooth S).contDiffAt.log (U_pos S hp).ne')
  have Vs:ContDiffAt ℝ ∞ (nativeAxisSquarePotential S T north η) (m z):=
    (as.sub ((contDiffAt_const.add (bs.pow 2)).log (by positivity))).sub
      (contDiffAt_const.mul (bs.pow 2))
  exact ((Vs.comp z (logCornerMap_smooth _ _ _ _).contDiffAt).add
    (logCorner_logRadius_smooth hr).contDiffAt).sub contDiffAt_const

private theorem logCornerw_smoothAt_interior (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){z:OrbitPlane}
    (hp:logCornerMap S.μ left north r0 z∈Exterior):
    ContDiffAt ℝ ∞ (logCornerw S T left north r0) z:=by
  have qs:ContDiffAt ℝ ∞ (actualTargetBackground S T).q (logCornerMap S.μ left north r0 z):=
    (nativeRegularFields S T).conformalLogField_smoothOn.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hp)
  exact (qs.comp z (logCornerMap_smooth _ _ _ _).contDiffAt).add
    (logCorner_logRadius_smooth hr).contDiffAt

private theorem window_Icc_Ioo_ae (t l u:ℝ):
    (Icc t (t+1)×ˢ Ioo l u:Set OrbitPlane)=ᵐ[volume] Icc t (t+1)×ˢ Icc l u:=by
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Filter.EventuallyEq.rfl Ioo_ae_eq_Icc

private theorem window_real_volume (t l u:ℝ)(hlu:l≤u):
    (volume:Measure OrbitPlane).real (Icc t (t+1)×ˢ Ioo l u)=u-l:=by
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Ioo,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith:0≤t+1-t),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)]
  ring

private theorem window_integral_bound (t l u C:ℝ)(hlu:l≤u)(_hC:0≤C)
    (f:OrbitPlane→ℝ)(hf:ContinuousOn f (Icc t (t+1)×ˢ Ioo l u))
    (hb:∀z∈Icc t (t+1)×ˢ Ioo l u, |f z|≤C):
    IntegrableOn f (Icc t (t+1)×ˢ Icc l u) ∧
      (∫z in Icc t (t+1)×ˢ Icc l u,|f z|)≤C*(u-l):=by
  let E:Set OrbitPlane:=Icc t (t+1)×ˢ Ioo l u
  have hm:MeasurableSet E:=measurableSet_Icc.prod measurableSet_Ioo
  have ht:volume E≠⊤:=by
    change volume (Icc t (t+1)×ˢ Ioo l u)≠⊤
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hI:IntegrableOn (fun _:OrbitPlane=>C) E:=integrableOn_const ht
  have hi:IntegrableOn f E:=hI.mono' (hf.aestronglyMeasurable hm) (by
    filter_upwards [ae_restrict_mem hm] with z hz
    simpa [Real.norm_eq_abs] using hb z hz)
  have H:(∫z in E,|f z|)≤C*(u-l):=by
    calc _≤∫z in E,C:=setIntegral_mono_on hi.abs hI hm hb
      _=_:=by
        simp only [integral_const,smul_eq_mul,show (volume.restrict E).real univ=volume.real E by simp [measureReal_def]]
        rw [show volume.real E=u-l from window_real_volume t l u hlu,mul_comm]
  have he:=window_Icc_Ioo_ae t l u
  rw [IntegrableOn,←Measure.restrict_congr_set he]
  exact ⟨hi,H⟩

/-- Each individual background has a finite supremum of the full
unit-window expression (3.1) in its logarithmic corner chart.
This theorem does not produce a bound uniform in the backgrounds. -/
theorem logCornerIndividual_window_finite (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 B:ℝ}(hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)
    (hB:0≤B)(hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B):
    ∃ C≥0,∀t:ℝ,0≤t→
      let sigma:=logCornerSigma S left north r0
      let W:=logCornerW S T left north r0 (axisSquareEta B)
      let w:=logCornerw S T left north r0
      let F:=fun z=>Real.sqrt (conformalDot 1 sigma sigma z)
      let H:=fun z=> -conformalLaplacian 1 W z
      let G:=fun z=> -conformalLaplacian 1 w z
      IntegrableOn F (Icc t (t+1)×ˢ Icc 0 (Real.pi/2)) ∧
      IntegrableOn H (Icc t (t+1)×ˢ Icc 0 (Real.pi/3)) ∧
      IntegrableOn G (Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2)) ∧
      (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/2),F z)+
        (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/3),H z)+
        (∫z in Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2),G z)≤C:=by
  obtain ⟨K,hK,HK⟩:=logCornerIndividual_pointwise_bound S T left north hr hrx hry hB hb
  let sigma:=logCornerSigma S left north r0
  let W:=logCornerW S T left north r0 (axisSquareEta B)
  let w:=logCornerw S T left north r0
  let F:=fun z=>Real.sqrt (conformalDot 1 sigma sigma z)
  let H:=fun z=> -conformalLaplacian 1 W z
  let G:=fun z=> -conformalLaplacian 1 w z
  let C:=Real.sqrt K*(Real.pi/2)+K*(Real.pi/3)+K*(Real.pi/2-Real.pi/6)
  have hπ:0≤Real.pi/2-Real.pi/6:=by linarith [Real.pi_pos]
  refine ⟨C,by dsimp [C];exact add_nonneg (add_nonneg (by positivity) (by positivity)) (mul_nonneg hK hπ),?_⟩
  intro t ht
  have hpx:r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hpy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hsigma:ContDiff ℝ ∞ sigma:=
    (S.a_smooth.comp (logCornerMap_smooth _ _ _ _)).add (logCorner_logRadius_smooth hr)
  have hF:Continuous F:=Real.continuous_sqrt.comp
    ((continuous_const.mul ((orbD_smooth hsigma 0).continuous.mul (orbD_smooth hsigma 0).continuous)).add
      ((orbD_smooth hsigma 1).continuous.mul (orbD_smooth hsigma 1).continuous))
  have hHF:ContinuousOn H (Icc t (t+1)×ˢ Ioo 0 (Real.pi/3)):=by
    intro z hz
    exact ((conformalLaplacian_continuousAt' 1 (logCornerW_smoothAt_interior S T left north hr _
      (logCornerMap_interior S.μ_pos hr hpx hpy left north (ht.trans hz.1.1)
        ⟨hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩))).neg).continuousWithinAt
  have hGF:ContinuousOn G (Icc t (t+1)×ˢ Ioo (Real.pi/6) (Real.pi/2)):=by
    intro z hz
    exact ((conformalLaplacian_continuousAt' 1 (logCornerw_smoothAt_interior S T left north hr
      (logCornerMap_interior S.μ_pos hr hpx hpy left north (ht.trans hz.1.1)
        ⟨by linarith [hz.2.1,Real.pi_pos],hz.2.2⟩))).neg).continuousWithinAt
  have hFbound(z:OrbitPlane)(hz:z∈Icc t (t+1)×ˢ Ioo 0 (Real.pi/2)):|F z|≤Real.sqrt K:=by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (HK z (ht.trans hz.1.1) hz.2).1
  have hHbound(z:OrbitPlane)(hz:z∈Icc t (t+1)×ˢ Ioo 0 (Real.pi/3)):|H z|≤K:=by
    have E:=(HK z (ht.trans hz.1.1) ⟨hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩).2.1 hz.2.2.le
    exact (abs_of_nonneg E.1).trans_le E.2
  have hGbound(z:OrbitPlane)(hz:z∈Icc t (t+1)×ˢ Ioo (Real.pi/6) (Real.pi/2)):|G z|≤K:=by
    have E:=(HK z (ht.trans hz.1.1) ⟨by linarith [hz.2.1,Real.pi_pos],hz.2.2⟩).2.2 hz.2.1.le
    exact (abs_of_nonneg E.1).trans_le E.2
  obtain ⟨hiF,hBF⟩:=window_integral_bound t 0 (Real.pi/2) (Real.sqrt K)
    (by positivity) (Real.sqrt_nonneg _) F hF.continuousOn hFbound
  obtain ⟨hiH,hBH⟩:=window_integral_bound t 0 (Real.pi/3) K
    (by positivity) hK H hHF hHbound
  obtain ⟨hiG,hBG⟩:=window_integral_bound t (Real.pi/6) (Real.pi/2) K
    (by linarith [Real.pi_pos]) hK G hGF hGbound
  refine ⟨hiF,hiH,hiG,?_⟩
  have EF:(∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/2),F z)≤
      ∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/2),|F z|:=
    integral_mono hiF hiF.abs (fun z=>le_abs_self _)
  have EH:(∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/3),H z)≤
      ∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/3),|H z|:=
    integral_mono hiH hiH.abs (fun z=>le_abs_self _)
  have EG:(∫z in Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2),G z)≤
      ∫z in Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2),|G z|:=
    integral_mono hiG hiG.abs (fun z=>le_abs_self _)
  change (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/2),F z)+
    (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/3),H z)+
    (∫z in Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2),G z)≤C
  dsimp [C]
  linarith only [EF,EH,EG,hBF,hBH,hBG]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
