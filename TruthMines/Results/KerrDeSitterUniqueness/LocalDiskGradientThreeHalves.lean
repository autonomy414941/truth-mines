/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientCompactness
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! # Local three-halves gradient moment

The first-moment defect relative to the actual smooth radial mean
is controlled by convolution with the inverse-distance kernel.
Hölder against the finite positive source measure and planar
Tonelli yield its three-halves moment. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff ENNReal NNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private def inversePotential (R:ℝ)(ν:Measure Plane)(x:Plane):ℝ≥0∞:=
  ∫⁻ y,ENNReal.ofReal (inverseDiskKernel R (y-x)) ∂ν

private theorem inversePotential_measurable (R:ℝ)(ν:Measure Plane)[SFinite ν]:
    Measurable (inversePotential R ν):=
  Measurable.lintegral_prod_right' ((inverseDiskKernel_measurable R).ennreal_ofReal.comp
    (measurable_snd.sub measurable_fst))

/-- The actual inverse-distance kernel convolution on any finite
positive source measure has the predicted planar three-halves
moment, without a density bound. -/
private theorem inversePotential_threeHalves {R:ℝ}(hR:0<R)
    (ν:Measure Plane)[IsFiniteMeasure ν]:
    (∫⁻x,(inversePotential R ν x)^(3/2:ℝ))≤
      (ν univ)^(3/2:ℝ)*ENNReal.ofReal (surfaceMass*(R^(1/2:ℝ)/(1/2))) :=by
  let K (x:Plane):ℝ≥0∞:=ENNReal.ofReal (inverseDiskKernel R x)
  have hK:Measurable K:=(inverseDiskKernel_measurable R).ennreal_ofReal
  have hpq:(3/2:ℝ).HolderConjugate 3:=Real.holderConjugate_iff.mpr (by norm_num)
  let J(x:Plane):ℝ≥0∞:=∫⁻y,K (y-x)^(3/2:ℝ) ∂ν
  have hmJ:Measurable J:=Measurable.lintegral_prod_right'
    ((hK.comp (measurable_snd.sub measurable_fst)).pow_const _)
  have hpt(x:Plane):(inversePotential R ν x)^(3/2:ℝ)≤J x*(ν univ)^(1/2:ℝ):=by
    have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
      (f:=fun y=>K (y-x)) (g:=fun _=>1)
      (hK.comp (measurable_id.sub measurable_const)).aemeasurable aemeasurable_const
    have E:inversePotential R ν x≤(J x)^(1/(3/2):ℝ)*(ν univ)^(1/3:ℝ):=by
      simpa [inversePotential,J,K,Pi.mul_apply] using H
    have E':=(ENNReal.rpow_le_rpow E (by norm_num:0≤(3/2:ℝ)))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      show (1/(3/2):ℝ)*(3/2)=1 by norm_num,ENNReal.rpow_one,
      show (1/3:ℝ)*(3/2)=1/2 by norm_num] at E'
    exact E'
  have hJ:(∫⁻x,J x)=(ν univ)*ENNReal.ofReal (surfaceMass*(R^(1/2:ℝ)/(1/2))):=by
    unfold J
    rw [lintegral_lintegral_swap ((hK.comp (measurable_snd.sub measurable_fst)).pow_const _).aemeasurable]
    have H (y:Plane):(∫⁻x,K (y-x)^(3/2:ℝ))=
        ENNReal.ofReal (surfaceMass*(R^(1/2:ℝ)/(1/2))):=by
      rw [lintegral_translate_sub (fun x=>K x^(3/2:ℝ)) (hK.pow_const _) y]
      dsimp [K]
      simpa only [show (2:ℝ)-3/2=1/2 by norm_num] using
        inverseDiskKernel_power_integral hR (by norm_num:0<(3/2:ℝ)) (by norm_num:(3/2:ℝ)<2)
    simp_rw [H,lintegral_const,mul_comm]
  calc
    _≤∫⁻x,J x*(ν univ)^(1/2:ℝ):=lintegral_mono hpt
    _=(∫⁻x,J x)*(ν univ)^(1/2:ℝ):=
      lintegral_mul_const'' _ hmJ.aemeasurable
    _=_:=by
      rw [hJ,mul_right_comm]
      congr 1
      calc ν univ*(ν univ)^(1/2:ℝ)=(ν univ)^(1:ℝ)*(ν univ)^(1/2:ℝ):=by rw [ENNReal.rpow_one]
        _=_:=by rw [←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)];norm_num

private theorem partial_defect_threeHalves {R M:ℝ}(hR:0<R)(hM:0≤M)(c:Plane)
    {u:Plane→ℝ}(hu:ContDiff ℝ ∞ u)
    (hsource:(∫y in ball c (3*R),|Laplacian.laplacian u y|)≤M)(j:Fin 2):
    (∫x in ball c R,|partialDeriv j u x-radialSmoothMean R (partialDeriv j u) x|^(3/2:ℝ))≤
      (1/surfaceMass)^(3/2:ℝ)*M^(3/2:ℝ)*(surfaceMass*(R^(1/2:ℝ)/(1/2))) :=by
  let f:=fun y=>|Laplacian.laplacian u y|
  have hf:Continuous f:=(laplacian_continuous hu).abs
  have hf0(y:Plane):0≤f y:=abs_nonneg _
  let ν:=diskSourceMeasure f c (3*R)
  let : IsFiniteMeasure ν:=diskSourceMeasure_finite hf c (3*R)
  have hν:ν univ≤ENNReal.ofReal M:=by
    have E:ν.real univ=∫y in ball c (3*R),f y:=diskSourceMeasure_mass hf hf0 c (3*R)
    rw [←ENNReal.ofReal_toReal (measure_ne_top ν univ)]
    exact ENNReal.ofReal_le_ofReal (by rw [←show ν.real univ=(ν univ).toReal from rfl,E]; exact hsource)
  let d:=partialDeriv j u
  let D(x:Plane):ℝ:=|d x-radialSmoothMean R d x|
  have hD:Continuous D:=((partialDeriv_smooth hu j).continuous.sub
    (radialSmoothMean_continuous hR (partialDeriv_smooth hu j).continuous)).abs
  have hI:IntegrableOn (fun x=>D x^(3/2:ℝ)) (ball c R):=
    continuous_integrableOn_ball (hD.rpow_const (fun _=>Or.inr (by norm_num:0≤(3/2:ℝ)))) _ _
  have hpt(x:Plane)(hx:x∈ball c R):
      ENNReal.ofReal (D x)≤ENNReal.ofReal (1/surfaceMass)*inversePotential R ν x:=by
    have H:=partial_radialMean_defect hu j hR x
    have hsub:ball x R⊆ball c (3*R):=by
      intro y hy
      rw [mem_ball] at *
      linarith [dist_triangle y x c]
    have E:(∫ y in ball (0:Plane) R,f (y+x)*‖y‖⁻¹)=
        ∫ y,inverseDiskKernel R (y-x) ∂ν:=by
      rw [show (fun y=>f (y+x)*‖y‖⁻¹)=fun y=>f (y+x)*‖y+x-x‖⁻¹ by funext y;simp,
        integral_ball_translate (fun y=>f y*‖y-x‖⁻¹),integral_diskSourceMeasure hf hf0,
        ←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy:y∈ball x R
      · rw [indicator_of_mem hy,indicator_of_mem (hsub hy)]
        have hm:y-x∈ball (0:Plane) R:=by simpa [mem_ball,dist_eq_norm] using hy
        simp [inverseDiskKernel,hm]
      · rw [indicator_of_notMem hy]
        have hm:y-x∉ball (0:Plane) R:=by simpa [mem_ball,dist_eq_norm] using hy
        by_cases hy':y∈ball c (3*R) <;> simp [inverseDiskKernel,hm,hy']
    have hmp:MeasurePreserving (fun y:Plane=>y-x) volume volume:=
      by simpa [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Plane) (-x)
    have hK:Integrable (fun y=>inverseDiskKernel R (y-x)) volume:=
      hmp.integrable_comp_of_integrable (inverseDiskKernel_integrable hR)
    have hKν:Integrable (fun y=>inverseDiskKernel R (y-x)) ν:=
      integrable_diskSourceMeasure hf hf0 hK.integrableOn
    have I:ENNReal.ofReal (∫y,inverseDiskKernel R (y-x) ∂ν)=inversePotential R ν x:=
      ofReal_integral_eq_lintegral_ofReal hKν (Eventually.of_forall fun _=>inverseDiskKernel_nonneg _ _)
    change D x≤(∫y in ball (0:Plane) R,f (y+x)*‖y‖⁻¹)/surfaceMass at H
    rw [E,div_eq_inv_mul] at H
    simpa only [one_div,ENNReal.ofReal_mul (inv_nonneg.mpr surfaceMass_pos.le),I] using
      ENNReal.ofReal_le_ofReal H
  have hK:=inversePotential_threeHalves hR ν
  have hD0(x:Plane):0≤D x:=abs_nonneg _
  have hle:(∫⁻x in ball c R,ENNReal.ofReal (D x^(3/2:ℝ)))≤
      ENNReal.ofReal ((1/surfaceMass)^(3/2:ℝ)*M^(3/2:ℝ)*
        (surfaceMass*(R^(1/2:ℝ)/(1/2)))):=by
    calc
      _≤∫⁻x in ball c R,(ENNReal.ofReal (1/surfaceMass))^(3/2:ℝ)*
          (inversePotential R ν x)^(3/2:ℝ):=setLIntegral_mono' measurableSet_ball (fun x hx=>by
        rw [←ENNReal.ofReal_rpow_of_nonneg (hD0 x) (by norm_num)]
        have H:=ENNReal.rpow_le_rpow (hpt x hx) (by norm_num:0≤(3/2:ℝ))
        rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at H)
      _≤∫⁻x,(ENNReal.ofReal (1/surfaceMass))^(3/2:ℝ)*(inversePotential R ν x)^(3/2:ℝ):=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _=(ENNReal.ofReal (1/surfaceMass))^(3/2:ℝ)*∫⁻x,(inversePotential R ν x)^(3/2:ℝ):=
        lintegral_const_mul'' _ ((inversePotential_measurable R ν).pow_const _).aemeasurable
      _≤(ENNReal.ofReal (1/surfaceMass))^(3/2:ℝ)*(ν univ)^(3/2:ℝ)*
          ENNReal.ofReal (surfaceMass*(R^(1/2:ℝ)/(1/2))):=by
        rw [mul_assoc]
        exact mul_le_mul_right hK _
      _≤_:=by
        rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_one surfaceMass_pos.le) _)
            (Real.rpow_nonneg hM _)),
          ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg zero_le_one surfaceMass_pos.le) _),
          ←ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_one surfaceMass_pos.le) (by norm_num),
          ←ENNReal.ofReal_rpow_of_nonneg hM (by norm_num)]
        exact mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow hν (by norm_num)) _) _
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>Real.rpow_nonneg (hD0 x) _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by have H:=surfaceMass_pos;positivity)).mp hle

private theorem rpow_threeHalves_add_le {a b:ℝ}(ha:0≤a)(hb:0≤b):
    (a+b)^(3/2:ℝ)≤(2:ℝ)^(3/2:ℝ)*(a^(3/2:ℝ)+b^(3/2:ℝ)):=by
  rcases le_total a b with h|h
  · calc _≤(2*b)^(3/2:ℝ):=Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (by norm_num)
      _≤_:=by
        rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) hb]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by positivity)
  · calc _≤(2*a)^(3/2:ℝ):=Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (by norm_num)
      _≤_:=by
        rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) ha]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by positivity)

/-- Uniform ordinary local gradient three-halves moment for a global
smooth representative. Both the signed source and true gradient
have the specified local L¹ masses. -/
theorem gradient_threeHalves_bound_global {R M N:ℝ}
    (hR:0<R)(hM:0≤M)(hN:0≤N):
    ∃ C≥0,∀(c:Plane)(u:Plane→ℝ),ContDiff ℝ ∞ u→
      (∫y in ball c (3*R),|Laplacian.laplacian u y|)≤M→
      (∫y in ball c (3*R),‖fderiv ℝ u y‖)≤N→
      IntegrableOn (fun y=>‖fderiv ℝ u y‖^(3/2:ℝ)) (ball c R)∧
      (∫y in ball c R,‖fderiv ℝ u y‖^(3/2:ℝ))≤C:=by
  obtain ⟨K,hK,HK⟩:=diskConvolution_uniform_bound (radialMeanKernel_smooth R).continuous
    hR (radialMeanKernel_tsupport hR)
  let D:=(1/surfaceMass)^(3/2:ℝ)*M^(3/2:ℝ)*(surfaceMass*(R^(1/2:ℝ)/(1/2)))
  have hD:0≤D:=by dsimp [D];have H:=surfaceMass_pos;positivity
  let B:=(2:ℝ)^(3/2:ℝ)*(D+Real.pi*R^2*(K*N)^(3/2:ℝ))
  have hB:0≤B:=by dsimp [B];positivity
  let C:=(2:ℝ)^(3/2:ℝ)*(B+B)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro c u hu hs hg
  have Hgrad:Continuous (fun y=>‖fderiv ℝ u y‖):=(hu.continuous_fderiv (by simp)).norm
  have hgrad (j:Fin 2)(y:Plane):|partialDeriv j u y|≤‖fderiv ℝ u y‖:=by
    unfold partialDeriv
    simpa [Real.norm_eq_abs,norm_stdBasis] using (fderiv ℝ u y).le_opNorm (stdBasis j)
  have Hpartial(j:Fin 2):(∫y in ball c (2*R),|partialDeriv j u y|)≤N:=by
    apply le_trans _ hg
    calc
      _≤∫y in ball c (2*R),‖fderiv ℝ u y‖:=setIntegral_mono_on
        (continuous_integrableOn_ball (partialDeriv_smooth hu j).continuous.abs _ _)
        (continuous_integrableOn_ball Hgrad _ _) measurableSet_ball (fun y _=>hgrad j y)
      _≤_:=setIntegral_mono_set (continuous_integrableOn_ball Hgrad _ _)
        (Eventually.of_forall fun _=>norm_nonneg _) (ball_subset_ball (by linarith)).eventuallySubset
  have Hmean(j:Fin 2)(x:Plane)(hx:x∈ball c R):
      |radialSmoothMean R (partialDeriv j u) x|≤K*N:=by
    rw [radialSmoothMean_eq_convolution,←Real.norm_eq_abs]
    exact (HK _ (partialDeriv_smooth hu j).continuous c x hx).trans
      (mul_le_mul_of_nonneg_left (Hpartial j) hK)
  have hpartI(j:Fin 2):IntegrableOn (fun x=>|partialDeriv j u x|^(3/2:ℝ)) (ball c R):=
    continuous_integrableOn_ball ((partialDeriv_smooth hu j).continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num:0≤(3/2:ℝ)))) _ _
  have Hpart(j:Fin 2):(∫x in ball c R,|partialDeriv j u x|^(3/2:ℝ))≤B:=by
    let e(x:Plane):=|partialDeriv j u x-radialSmoothMean R (partialDeriv j u) x|
    have he:Continuous e:=((partialDeriv_smooth hu j).continuous.sub
      (radialSmoothMean_continuous hR (partialDeriv_smooth hu j).continuous)).abs
    have heI:IntegrableOn (fun x=>e x^(3/2:ℝ)) (ball c R):=
      continuous_integrableOn_ball (he.rpow_const (fun _=>Or.inr (by norm_num:0≤(3/2:ℝ)))) _ _
    have heB:(∫x in ball c R,e x^(3/2:ℝ))≤D:=partial_defect_threeHalves hR hM c hu hs j
    have hKN:0≤K*N:=mul_nonneg hK hN
    have hpt(x:Plane)(hx:x∈ball c R):|partialDeriv j u x|^(3/2:ℝ)≤
        (2:ℝ)^(3/2:ℝ)*(e x^(3/2:ℝ)+(K*N)^(3/2:ℝ)):=by
      have H:|partialDeriv j u x|≤e x+K*N:=by
        calc |partialDeriv j u x|=|(partialDeriv j u x-radialSmoothMean R (partialDeriv j u) x)+
            radialSmoothMean R (partialDeriv j u) x|:=by rw [sub_add_cancel]
          _≤e x+|radialSmoothMean R (partialDeriv j u) x|:=abs_add_le _ _
          _≤_:=add_le_add_right (Hmean j x hx) _
      exact (Real.rpow_le_rpow (abs_nonneg _) H (by norm_num)).trans
        (rpow_threeHalves_add_le (abs_nonneg _) hKN)
    have hCI:IntegrableOn (fun _:Plane=>(K*N)^(3/2:ℝ)) (ball c R):=
      integrableOn_const measure_ball_lt_top.ne
    calc
      _≤∫x in ball c R,(2:ℝ)^(3/2:ℝ)*(e x^(3/2:ℝ)+(K*N)^(3/2:ℝ)):=
        setIntegral_mono_on (hpartI j) ((heI.add hCI).const_mul _) measurableSet_ball hpt
      _≤B:=by
        rw [integral_const_mul,integral_add heI hCI]
        have E:(∫x in ball c R,(K*N)^(3/2:ℝ))=Real.pi*R^2*(K*N)^(3/2:ℝ):=by
          simp only [integral_const,smul_eq_mul,show (volume.restrict (ball c R)).real univ=
            volume.real (ball c R) by simp [measureReal_def]]
          rw [plane_ball_real_volume c hR.le]
        rw [E]
        exact mul_le_mul_of_nonneg_left (add_le_add_left heB _) (by positivity)
  have hj(x:Plane):‖fderiv ℝ u x‖≤|partialDeriv 0 u x|+|partialDeriv 1 u x|:=by
    have H:‖fderiv ℝ u x‖^2=gradSq u x:=gradientMagnitude_sq_eq_gradSq _ _
    simp only [gradSq,Fin.sum_univ_two] at H
    nlinarith [norm_nonneg (fderiv ℝ u x),abs_nonneg (partialDeriv 0 u x),
      abs_nonneg (partialDeriv 1 u x),sq_abs (partialDeriv 0 u x),sq_abs (partialDeriv 1 u x),
      mul_nonneg (abs_nonneg (partialDeriv 0 u x)) (abs_nonneg (partialDeriv 1 u x))]
  have hI:IntegrableOn (fun y=>‖fderiv ℝ u y‖^(3/2:ℝ)) (ball c R):=
    continuous_integrableOn_ball (Hgrad.rpow_const (fun _=>Or.inr (by norm_num:0≤(3/2:ℝ)))) _ _
  refine ⟨hI,?_⟩
  calc
    _≤∫x in ball c R,(2:ℝ)^(3/2:ℝ)*(|partialDeriv 0 u x|^(3/2:ℝ)+|partialDeriv 1 u x|^(3/2:ℝ)):=
      setIntegral_mono_on hI (((hpartI 0).add (hpartI 1)).const_mul _) measurableSet_ball
        (fun x _=>(Real.rpow_le_rpow (norm_nonneg _) (hj x) (by norm_num)).trans
          (rpow_threeHalves_add_le (abs_nonneg _) (abs_nonneg _)))
    _≤C:=by
      rw [integral_const_mul,integral_add (hpartI 0) (hpartI 1)]
      exact mul_le_mul_of_nonneg_left (add_le_add (Hpart 0) (Hpart 1)) (by positivity)

/-- The actual local three-halves moment on the inner disk.
The local smooth extension preserves the original first derivatives
and Laplacian throughout the larger physical disk. -/
theorem gradient_threeHalves_bound {R M N:ℝ}
    (hR:0<R)(hM:0≤M)(hN:0≤N):
    ∃ C≥0,∀(c:Plane)(u:Plane→ℝ),ContDiffOn ℝ ∞ u (ball c (4*R))→
      (∫y in ball c (3*R),|Laplacian.laplacian u y|)≤M→
      (∫y in ball c (3*R),‖fderiv ℝ u y‖)≤N→
      IntegrableOn (fun y=>‖fderiv ℝ u y‖^(3/2:ℝ)) (ball c R)∧
      (∫y in ball c R,‖fderiv ℝ u y‖^(3/2:ℝ))≤C:=by
  obtain ⟨C,hC,H⟩:=gradient_threeHalves_bound_global hR hM hN
  refine ⟨C,hC,?_⟩
  intro c u hu hs hg
  obtain ⟨v,vs,ve,vl⟩:=exists_smooth_disk_extension (by linarith:0<3*R)
    (by linarith:3*R<4*R) hu
  have hd:EqOn (fderiv ℝ v) (fderiv ℝ u) (ball c (3*R)):=by
    intro y hy
    have E:v=ᶠ[𝓝 y]u:=by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      exact ve (ball_subset_closedBall hw)
    exact E.fderiv_eq
  have hS:(∫y in ball c (3*R),|Laplacian.laplacian v y|)≤M:=by
    have E:(∫y in ball c (3*R),|Laplacian.laplacian v y|)=
        ∫y in ball c (3*R),|Laplacian.laplacian u y|:=
      setIntegral_congr_fun measurableSet_ball (fun y hy=>congrArg abs (vl hy))
    rwa [E]
  have hG:(∫y in ball c (3*R),‖fderiv ℝ v y‖)≤N:=by
    have E:(∫y in ball c (3*R),‖fderiv ℝ v y‖)=
        ∫y in ball c (3*R),‖fderiv ℝ u y‖:=
      setIntegral_congr_fun measurableSet_ball (fun y hy=>congrArg norm (hd hy))
    rwa [E]
  obtain ⟨hi,hb⟩:=H c v vs hS hG
  have E:EqOn (fun y=>‖fderiv ℝ v y‖^(3/2:ℝ)) (fun y=>‖fderiv ℝ u y‖^(3/2:ℝ)) (ball c R):=
    fun y hy=>congrArg (fun d:Plane→L[ℝ]ℝ=>‖d‖^(3/2:ℝ)) (hd (ball_subset_ball (by linarith) hy))
  exact ⟨hi.congr_fun E measurableSet_ball,by rwa [←setIntegral_congr_fun measurableSet_ball E]⟩


end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
