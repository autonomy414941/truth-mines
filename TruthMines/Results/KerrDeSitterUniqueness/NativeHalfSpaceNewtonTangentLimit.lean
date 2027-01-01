/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHalfSpaceNewtonSubtracted
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHalfSpaceNewtonSubtracted
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic

/-! # The actual one-sided tangential Newton Hessian cutoff limit

The literal tangential cancellation splits the second cutoff
convolution into the absolutely integrable subtracted Hessian
and the separated first-kernel term. The true puncture defect
has a uniform positive power bound. Its continuous limit is
the derivative of the genuine uncut gradient along tangential
lines, including lines in the flat boundary. This is not a
full-space second Fréchet derivative or a normal-normal estimate.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

def halfNewtonTangentialHessian {m:ℕ}(c:E (m+1))(R:ℝ)
    (χ f:E (m+1)→ℝ)(i j:Fin (m+1))(x:E (m+1)):ℝ:=
  (∫y in halfNewtonRegion m c (3*R),
      χ y*(f y-f x)*partialDeriv i (partialDeriv j (gamma (m+1))) (x-y))+
    f x*(∫y in halfSpaceSet m,partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y))

private theorem halfNewton_cutoff_separated {m:ℕ}{R:ℝ}(_hR:0<R)(c:E (m+1))
    (χ:E (m+1)→ℝ)(hχ1:EqOn χ (fun _=>1) (ball c (2*R)))
    (i:Fin (m+1))(x:E (m+1))(hx:x∈closedBall c R)
    (y:E (m+1))(hy:partialDeriv i χ y≠0):R≤‖x-y‖:=by
  have hnot:y∉ball c (2*R):=by
    intro h
    have H:χ=ᶠ[𝓝 y](fun _=>1):=by
      filter_upwards [isOpen_ball.mem_nhds h] with z hz
      exact hχ1 hz
    apply hy
    unfold partialDeriv
    rw [H.fderiv_eq,fderiv_const_apply]
    rfl
  have hd:2*R≤dist y c:=not_lt.mp hnot
  have hx':dist x c≤R:=hx
  have J:=dist_triangle y x c
  rw [dist_comm y x,dist_eq_norm x y] at J
  linarith

/-- Both terms defining the one-sided tangential Hessian are
ordinarily integrable at every inner closed-half-ball point,
and the true second cutoff gradient coordinate converges to
their sum uniformly with a positive alpha power. -/
theorem halfNewton_tangential_cutoff_error {m:ℕ}(hm:2≤m)
    {R:ℝ}(hR:0<R)(c:E (m+1))(χ f:E (m+1)→ℝ)
    (hχ:ContDiff ℝ ∞ χ)(hχc:HasCompactSupport χ)(hχsup:tsupport χ⊆closedBall c (3*R))
    (hχ1:EqOn χ (fun _=>1) (ball c (2*R)))
    {α K:ℝ≥0}(hα:0<α)(hf:HolderOnWith K α f (halfNewtonRegion m c (3*R)))
    (i j:Fin (m+1))(hi:i≠0):
    let F:=halfNewtonSource c R χ f
    let H:=halfNewtonTangentialHessian c R χ f i j
    ∃C≥0,
      (∀x∈halfNewtonRegion m c R,
        IntegrableOn (fun y=>χ y*(f y-f x)*partialDeriv i (partialDeriv j (gamma (m+1))) (x-y))
          (halfNewtonRegion m c (3*R))∧
        IntegrableOn (fun y=>partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y)) (halfSpaceSet m))∧
      ∀ε∈Ioo 0 (R/2),∀x∈halfNewtonRegion m c R,
        |partialDeriv i (partialDeriv j (euclideanConvolution F (cutGamma ε))) x-H x|≤C*(3*ε)^(α:ℝ):=by
  classical
  let A:=halfNewtonRegion m c (3*R)
  let D:=halfNewtonRegion m c R
  let P:=halfSpaceSet m
  let F:=halfNewtonSource c R χ f
  let H:=halfNewtonTangentialHessian c R χ f i j
  have hA:IsCompact A:=halfNewtonRegion_compact ..
  have hAm:MeasurableSet A:=hA.measurableSet
  have hPm:MeasurableSet P:=(isClosed_halfSpaceSet m).measurableSet
  have hFI:Integrable F:=(halfNewtonSource_integrable c R χ f hχ.continuous hα hf).1
  have hfA:ContinuousOn f A:=hf.continuousOn hα
  obtain ⟨M0,HM⟩:=hA.exists_bound_of_continuousOn hχ.continuous.continuousOn
  let M:=max M0 0
  have hM:0≤M:=le_max_right _ _
  have hχM(y:E (m+1))(hy:y∈A):|χ y|≤M:=(Real.norm_eq_abs _ ▸ HM y hy).trans (le_max_left _ _)
  let k:=partialDeriv i (partialDeriv j (gamma (m+1)))
  let S:=euclideanSurfaceMass (m+1)
  have hS:0<S:=euclideanSurfaceMass_pos (by omega)
  let B0:=(((m+1:ℕ):ℝ)+1)/S
  have hB0:0≤B0:=by positivity
  have hk:Measurable k:=partial_kernel_measurable _ _
  have hSep(x:E (m+1))(hx:x∈D)(y:E (m+1))(_hy:y∈P)(hn:partialDeriv i χ y≠0):
      R≤‖x-y‖:=halfNewton_cutoff_separated hR c χ hχ1 i x hx.2 y hn
  have hUncut(x:E (m+1))(hx:x∈D):
      IntegrableOn (fun y=>χ y*(f y-f x)*k (x-y)) A:=by
    apply (halfNewton_subtracted_radial_bound hR c χ f hχ.continuous hα hf hM hχM
      (by positivity:0<5*R) hB0 k hk x hx ?_).1
    intro y hy hne
    have hdist:‖x-y‖<5*R:=by
      have h:=dist_triangle x c y
      rw [dist_comm c y,dist_eq_norm x y] at h
      have hxr:dist x c≤R:=hx.2
      have hyr:dist y c≤3*R:=hy.2
      linarith
    have hpos:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    rw [radialPower,indicator_of_mem (show ‖x-y‖∈Ioo 0 (5*R) from ⟨hpos,hdist⟩)]
    exact gamma_second_partial_bound (by omega:3≤m+1) i j (sub_ne_zero.mpr hne.symm)
  obtain ⟨C0,hC0,HC0⟩:=cutGamma_second_partial_defect_bound (n:=m+1) (by omega:3≤m+1)
  let C:=M*(K:ℝ)*C0*S/(α:ℝ)
  have hαr:0<(α:ℝ):=hα
  have hC:0≤C:=by positivity
  refine ⟨C,hC,?_,?_⟩
  · intro x hx
    obtain ⟨hB,_,_⟩:=cutGamma_halfSpace_tangential_separated_bound hm
      (by positivity:0<R/4) hR (by linarith:2*(R/4)<R) χ hχ hχc i j hi x (hSep x hx)
    exact ⟨hUncut x hx,hB⟩
  · intro ε hε x hx
    let kε:=partialDeriv i (partialDeriv j (cutGamma (n:=m+1) ε))
    let Uε:=euclideanConvolution F (cutGamma ε)
    obtain ⟨_,_,_,hSecond⟩:=cutGamma_convolution_coordinate_second (by omega:3≤m+1) hε.1 hFI i j
    obtain ⟨hχI,_,_⟩:=cutGamma_halfSpace_tangential_cancellation hε.1 χ hχ hχc i j hi x
    obtain ⟨_,hSepEq,_⟩:=cutGamma_halfSpace_tangential_separated_bound hm hε.1 hR
      (by linarith [hε.2]) χ hχ hχc i j hi x (hSep x hx)
    have hI1:IntegrableOn (fun y=>χ y*f y*kε (x-y)) A:=
      ((hχ.continuous.continuousOn.mul hfA).mul
        ((partialDeriv_smooth (partialDeriv_smooth (cutGamma_smooth hε.1) j) i).continuous.comp
          (continuous_const.sub continuous_id)).continuousOn).integrableOn_compact hA
    have hχIA:IntegrableOn (fun y=>χ y*kε (x-y)) A:=hχI.mono_set inter_subset_left
    have hIS:IntegrableOn (fun y=>χ y*(f y-f x)*kε (x-y)) A:=
      ((hχ.continuous.continuousOn.mul (hfA.sub continuousOn_const)).mul
        ((partialDeriv_smooth (partialDeriv_smooth (cutGamma_smooth hε.1) j) i).continuous.comp
          (continuous_const.sub continuous_id)).continuousOn).integrableOn_compact hA
    have hS1:partialDeriv i (partialDeriv j Uε) x=∫y in A,χ y*f y*kε (x-y):=by
      rw [hSecond x]
      have E:(fun y=>F y*kε (x-y))=A.indicator (fun y=>χ y*f y*kε (x-y)):=by
        funext y
        by_cases hy:y∈A <;> simp [F,halfNewtonSource,A,hy]
      change (∫y,F y*kε (x-y))=_
      rw [E,integral_indicator hAm]
    have hS2:(∫y in A,χ y*f y*kε (x-y))=
        (∫y in A,χ y*(f y-f x)*kε (x-y))+f x*(∫y in A,χ y*kε (x-y)):=by
      rw [←integral_const_mul,←integral_add hIS (hχIA.const_mul (f x))]
      apply setIntegral_congr_fun hAm
      intro y _
      ring
    have hS3:(∫y in A,χ y*kε (x-y))=
        ∫y in P,χ y*kε (x-y):=by
      rw [←integral_indicator hAm,←integral_indicator hPm]
      congr 1
      funext y
      by_cases h:y∈A
      · rw [indicator_of_mem h,indicator_of_mem h.1]
      · rw [indicator_of_notMem h]
        by_cases hp:y∈P
        · rw [indicator_of_mem hp, image_eq_zero_of_notMem_tsupport (fun hts=>h ⟨hp,hχsup hts⟩),zero_mul]
        · rw [indicator_of_notMem hp]
    have hDsize:∀y∈A,y≠x→|kε (x-y)-k (x-y)|≤
        C0*radialPower (Ioo 0 (3*ε)) (-(m+1:ℕ):ℝ) (x-y):=
      fun y _ hy=>HC0 ε hε.1 i j _ (sub_ne_zero.mpr hy.symm)
    have hDm:Measurable (fun z=>kε z-k z):=(partial_kernel_measurable _ _).sub hk
    obtain ⟨_,hDef⟩:=halfNewton_subtracted_radial_bound hR c χ f hχ.continuous hα hf
      hM hχM (mul_pos (by norm_num:0<(3:ℝ)) hε.1) hC0 (fun z=>kε z-k z) hDm x hx hDsize
    have E:(∫y in A,χ y*(f y-f x)*kε (x-y))-
        (∫y in A,χ y*(f y-f x)*k (x-y))=
        ∫y in A,χ y*(f y-f x)*(kε (x-y)-k (x-y)):=by
      rw [←integral_sub hIS (hUncut x hx)]
      apply setIntegral_congr_fun hAm
      intro y _
      ring
    change |partialDeriv i (partialDeriv j Uε) x-H x|≤_
    rw [hS1,hS2,hS3,hSepEq]
    change |((∫y in A,χ y*(f y-f x)*kε (x-y))+
      f x*(∫y in P,partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y)))-
      ((∫y in A,χ y*(f y-f x)*k (x-y))+
      f x*(∫y in P,partialDeriv i χ y*partialDeriv j (gamma (m+1)) (x-y)))|≤_
    rw [show ∀a b d:ℝ,a+d-(b+d)=a-b by intros;ring,E]
    exact hDef.trans_eq (by dsimp [C,S];ring)

private theorem positive_power_sequence_zero {b:ℝ}(hb:0<b)(C:ℝ)
    {ε:ℕ→ℝ}(hε:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun n=>C*(3*ε n)^b) atTop (𝓝 0):=by
  have H:Tendsto (fun n=>3*ε n) atTop (𝓝 0):=by simpa using hε.const_mul (3:ℝ)
  have J:= (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto.comp H
  simpa [Function.comp_def,Real.zero_rpow hb.ne'] using J.const_mul C

/-- The continuous one-sided tangential Hessian limit is an actual
line derivative of the uncut Newton gradient, including the
boundary plane. No derivative in the normal direction is inferred
at the plane. -/
theorem halfNewton_tangential_gradient_derivative {m:ℕ}(hm:2≤m)
    {R:ℝ}(hR:0<R)(c:E (m+1))(χ f:E (m+1)→ℝ)
    (hχ:ContDiff ℝ ∞ χ)(hχc:HasCompactSupport χ)(hχsup:tsupport χ⊆closedBall c (3*R))
    (hχ1:EqOn χ (fun _=>1) (ball c (2*R)))
    {α K:ℝ≥0}(hα:0<α)(hf:HolderOnWith K α f (halfNewtonRegion m c (3*R)))
    {p q:ℝ}(hp:((m+1:ℕ):ℝ)<p)(hpq:p.HolderConjugate q)
    (i j:Fin (m+1))(hi:i≠0):
    let F:=halfNewtonSource c R χ f
    let U:=euclideanConvolution F (gamma (m+1))
    let H:=halfNewtonTangentialHessian c R χ f i j
    ContDiff ℝ 1 U∧ContinuousOn H (halfNewtonRegion m c R)∧
      ∀x∈halfSpaceSet m∩ball c R,
        HasDerivAt (fun t:ℝ=>partialDeriv j U (x+t • stdBasis i)) (H x) 0:=by
  let F:=halfNewtonSource c R χ f
  let U:=euclideanConvolution F (gamma (m+1))
  let H:=halfNewtonTangentialHessian c R χ f i j
  let D:=halfNewtonRegion m c R
  obtain ⟨hFI,hLp⟩:=halfNewtonSource_integrable c R χ f hχ.continuous hα hf
  have hp0:0<p:=hpq.pos
  have hF:=hLp p hp0
  have hC1:ContDiff ℝ 1 U:=(gamma_convolution_C1 (by omega:3≤m+1) hp hpq hF hFI).2.2.1
  obtain ⟨C,_,_,HC⟩:=halfNewton_tangential_cutoff_error hm hR c χ f hχ hχc hχsup hχ1 hα hf i j hi
  let ε:=fun n:ℕ=>(R/4)*(1/((n:ℝ)+1))
  have hε(n:ℕ):ε n∈Ioo 0 (R/2):=by
    refine ⟨by dsimp [ε];positivity,?_⟩
    have E:1/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact (mul_le_of_le_one_right (by positivity:R/4≥0) E).trans_lt (by linarith)
  have hεlim:Tendsto ε atTop (𝓝 0):=by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (R/4)
  let Uε:=fun n=>euclideanConvolution F (cutGamma (ε n))
  let Hε:=fun n=>partialDeriv i (partialDeriv j (Uε n))
  have hEps:∀n,Continuous (Hε n):=fun n=>
    (cutGamma_convolution_coordinate_second (by omega:3≤m+1) (hε n).1 hFI i j).2.1
  have hHlim:TendstoUniformlyOn Hε H atTop D:=by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [(positive_power_sequence_zero (show 0<(α:ℝ) from hα) C hεlim).eventually
      (Iio_mem_nhds hη)] with n hn x hx
    rw [Real.dist_eq,abs_sub_comm]
    exact (HC (ε n) (hε n) x hx).trans_lt hn
  have hHC:ContinuousOn H D:=hHlim.continuousOn
    (Eventually.of_forall fun n=>(hEps n).continuousOn).frequently
  obtain ⟨G,_,HG⟩:=gamma_convolution_gradient_cutoff_bound (by omega:3≤m+1) hp hpq hF hFI
  have hpα:0<1-((m+1:ℕ):ℝ)/p:=sub_pos.mpr ((div_lt_one hp0).2 hp)
  have hGrad(z:E (m+1)):Tendsto (fun n=>partialDeriv j (Uε n) z) atTop (𝓝 (partialDeriv j U z)):=by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [(positive_power_sequence_zero hpα G hεlim).eventually (Iio_mem_nhds hη)] with n hn
    rw [Real.dist_eq,abs_sub_comm]
    have J:|partialDeriv j U z-partialDeriv j (Uε n) z|≤‖fderiv ℝ U z-fderiv ℝ (Uε n) z‖:=by
      change ‖(fderiv ℝ U z-fderiv ℝ (Uε n) z) (stdBasis j)‖≤_
      exact ((fderiv ℝ U z-fderiv ℝ (Uε n) z).le_opNorm _).trans_eq (by rw [norm_stdBasis,mul_one])
    exact (J.trans (HG (ε n) (hε n).1 z)).trans_lt hn
  refine ⟨hC1,hHC,?_⟩
  intro x hx
  let d:=R-dist x c
  have hd:0<d:=sub_pos.mpr hx.2
  let L:=fun t:ℝ=>x+t • stdBasis i
  have hL:MapsTo L (Ioo (-d) d) D:=by
    intro t ht
    have J:dist (L t) x=|t|:=by
      rw [dist_eq_norm,show L t-x=t•stdBasis i by unfold L;abel,norm_smul,Real.norm_eq_abs,norm_stdBasis,mul_one]
    refine ⟨?_,?_⟩
    · change 0≤(x+t • stdBasis i) 0
      have E:(x+t • stdBasis i) 0=x 0:=by
        simp [stdBasis,EuclideanSpace.single,Ne.symm hi]
      rw [E]
      exact hx.1
    · change dist (L t) c≤R
      have E:=dist_triangle (L t) x c
      rw [J] at E
      have H0:|t|<d:=abs_lt.mpr ht
      dsimp [d] at H0
      linarith
  have hLine(t:ℝ):HasDerivAt L (stdBasis i) t:=by
    simpa only [L,one_smul] using ((hasDerivAt_id' t).smul_const (stdBasis i)).const_add x
  have hUni:TendstoUniformlyOn (fun n t=>Hε n (L t)) (fun t=>H (L t)) atTop (Ioo (-d) d):=by
    simpa only [Function.comp_def] using (hHlim.comp L).mono hL
  have hDer(n:ℕ)(t:ℝ)(_ht:t∈Ioo (-d) d):
      HasDerivAt (fun s=>partialDeriv j (Uε n) (L s)) (Hε n (L t)) t:=by
    have J:=(cutGamma_convolution_coordinate_second (by omega:3≤m+1) (hε n).1 hFI i j).1 (L t)
    have E:=J.comp_hasDerivAt t (hLine t)
    change HasDerivAt (fun s=>partialDeriv j (Uε n) (L s))
      (fderiv ℝ (partialDeriv j (Uε n)) (L t) (stdBasis i)) t
    rw [J.fderiv]
    exact E
  have J:=hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hUni
    (Eventually.of_forall hDer) (fun t _=>hGrad (L t)) (show (0:ℝ)∈Ioo (-d) d from ⟨by linarith,hd⟩)
  simpa [L,Function.comp_def] using J

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
