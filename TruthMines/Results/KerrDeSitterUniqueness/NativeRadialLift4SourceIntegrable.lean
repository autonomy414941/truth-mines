/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStaticDensityRadialEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonMeasure
import Mathlib.Tactic

/-! # Ordinary source integrability on a four-dimensional radial cylinder

Actual planar L¹ integrability on a finite rectangle and local
continuity on its interior transfer to the real radial lift. The
polar integration uses the genuine three radial coordinates and
their square radius Haar factor, with a null axis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The existing polar proof also gives its explicit ordinary
absolute moment bound with the genuine radial area factor. -/
theorem radialLift4_halfRect_abs_bound {R a b:ℝ}(_hR:0<R)
    {f:OrbitPlane→ℝ}(hf:ContinuousOn f (Ioo 0 R×ˢIoo a b))
    (hi:IntegrableOn f (Icc 0 R×ˢIcc a b) volume):
    IntegrableOn (lift4 f) (radialOpenCylinder4 R a b) volume∧
      (∫z in radialOpenCylinder4 R a b,|lift4 f z|)≤
        (R^2*(surfaceMeasure 3).real univ)*(∫p in Icc 0 R×ˢIcc a b,|f p|):=by
  let V:=Ioo (0:ℝ) R×ˢIoo a b
  let Z:=radialOpenCylinder4 R a b
  let g:=V.indicator f
  have hV:MeasurableSet V:=measurableSet_Ioo.prod measurableSet_Ioo
  have gm:Measurable g:=by
    have E:g=V.piecewise f (fun _=>0):=by
      funext p
      by_cases hp:p∈V <;> simp [g,hp]
    rw [E]
    exact hf.measurable_piecewise continuousOn_const hV
  have gi:Integrable g volume:=
    (integrable_indicator_iff hV).2 (hi.mono_set (fun p hp=>⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩))
  let P:=fun p:OrbitPlane=>ENNReal.ofReal |g p|
  have Pm:Measurable P:=ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp gm)
  have hPfin:(∫⁻ p,P p)<⊤:=by
    have H:=gi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at H
    simpa only [P,Real.norm_eq_abs] using H
  let F:=fun p:E₃×ℝ=>P (‖p.1‖,p.2)
  have Fm:Measurable F:=Pm.comp (continuous_fst.norm.prodMk continuous_snd).measurable
  let C:ℝ≥0∞:=ENNReal.ofReal (R^2)*(surfaceMeasure 3) univ
  have hCfin:C<⊤:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hL:(∫⁻ z:E₄,ENNReal.ofReal |lift4 g z|)≤C*(∫⁻ p,P p):=by
    change (∫⁻ z,F (radialSplit4 z))≤_
    rw [radialSplit4_volume.lintegral_comp Fm,lintegral_prod_symm _ Fm.aemeasurable]
    have hP:(∫⁻ p,P p)=(∫⁻ s:ℝ,∫⁻ r:ℝ,P (r,s)):=by
      rw [Measure.volume_eq_prod,lintegral_prod_symm _ Pm.aemeasurable]
    rw [hP,←lintegral_const_mul _ (Pm.lintegral_prod_left')]
    apply lintegral_mono
    intro s
    change (∫⁻ w:E₃,F (w,s))≤C*(∫⁻ r:ℝ,P (r,s))
    have hPr:Measurable (fun r:ℝ=>P (r,s)):=Pm.comp measurable_prodMk_right
    rw [newton_lintegral_polar3 (f:=fun w=>F (w,s)) (Fm.comp measurable_prodMk_right),
      ←lintegral_const_mul C hPr]
    have hle:(∫⁻ r in Ioi (0:ℝ),C*P (r,s))≤∫⁻ r:ℝ,C*P (r,s):=lintegral_mono' Measure.restrict_le_self le_rfl
    apply le_trans _ hle
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0:0<r:=hr
    have hn(w:UnitSphere 3):‖r•(w:E₃)‖=r:=by
      have hw:‖(w:E₃)‖=1:=by simpa only [mem_sphere,dist_zero_right] using w.property
      rw [norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos hr0]
    have HE:(∫⁻ w:UnitSphere 3,F (r•(w:E₃),s) ∂surfaceMeasure 3)=
        (surfaceMeasure 3) univ*P (r,s):=by
      calc
        _=∫⁻ _w:UnitSphere 3,P (r,s) ∂surfaceMeasure 3:=by
          apply lintegral_congr
          intro w
          simp only [F,hn]
        _=_:=by rw [lintegral_const,mul_comm]
    rw [HE]
    by_cases h:r<R
    · have H:ENNReal.ofReal (r^2)≤ENNReal.ofReal (R^2):=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr0.le h.le _)
      unfold C
      rw [←mul_assoc]
      exact mul_le_mul_left (mul_le_mul_left H _) _
    · have H:P (r,s)=0:=by
        have hn':(r,s)∉V:=fun hp=>h hp.1.2
        simp [P,g,indicator_of_notMem hn']
      rw [H,mul_zero,mul_zero,mul_zero]
  have hgI:Integrable (lift4 g) volume:=by
    refine ⟨(gm.comp radialPoint4_continuous.measurable).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact hL.trans_lt (ENNReal.mul_lt_top hCfin hPfin)
  have he:lift4 g=ᵐ[volume.restrict Z]lift4 f:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₄)) (radialOpenCylinder4_open _ _ _).measurableSet,
      ae_restrict_of_ae radialProj4_ae_ne_zero] with z hz hrad
    have hp:radialPoint4 z∈V:=⟨⟨norm_pos_iff.mpr hrad,hz.1⟩,hz.2⟩
    exact indicator_of_mem hp f
  refine ⟨hgI.integrableOn.congr he,?_⟩
  have hCeq:C=ENNReal.ofReal (R^2*(surfaceMeasure 3).real univ):=by
    unfold C
    rw [ENNReal.ofReal_mul (sq_nonneg R),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hC0:0≤R^2*(surfaceMeasure 3).real univ:=by positivity
  have hG0:0≤∫p:OrbitPlane,|g p|:=integral_nonneg fun _=>abs_nonneg _
  have hLreal:(∫z:E₄,|lift4 g z|)≤(R^2*(surfaceMeasure 3).real univ)*(∫p:OrbitPlane,|g p|):=by
    change (∫⁻ z:E₄,ENNReal.ofReal |lift4 g z|)≤C*(∫⁻ p:OrbitPlane,ENNReal.ofReal |g p|) at hL
    rw [hCeq,←ofReal_integral_eq_lintegral_ofReal hgI.abs (Eventually.of_forall fun _=>abs_nonneg _),
      ←ofReal_integral_eq_lintegral_ofReal gi.abs (Eventually.of_forall fun _=>abs_nonneg _),
      ←ENNReal.ofReal_mul hC0] at hL
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 hG0)).mp hL
  have hgc:(∫p:OrbitPlane,|g p|)≤∫p in Icc 0 R×ˢIcc a b,|f p|:=by
    have E:(fun p=>|g p|)=V.indicator (fun p=>|f p|):=by
      funext p
      by_cases hp:p∈V <;> simp [g,hp]
    rw [E,integral_indicator hV]
    exact setIntegral_mono_set hi.abs (Eventually.of_forall fun _=>abs_nonneg _)
      (show V⊆Icc 0 R×ˢIcc a b from fun p hp=>⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩).eventuallySubset
  calc
    _=∫z in Z,|lift4 g z|:=(integral_congr_ae (he.mono fun z hz=>congrArg abs hz)).symm
    _≤∫z:E₄,|lift4 g z|:=setIntegral_le_integral hgI.abs (Eventually.of_forall fun _=>abs_nonneg _)
    _≤_:=hLreal.trans (mul_le_mul_of_nonneg_left hgc hC0)

theorem radialLift4_halfRect_integrable {R a b:ℝ}(_hR:0<R)
    {f:OrbitPlane→ℝ}(hf:ContinuousOn f (Ioo 0 R×ˢIoo a b))
    (hi:IntegrableOn f (Icc 0 R×ˢIcc a b) volume):
    IntegrableOn (lift4 f) (radialOpenCylinder4 R a b) volume:=by
  exact (radialLift4_halfRect_abs_bound _hR hf hi).1

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
