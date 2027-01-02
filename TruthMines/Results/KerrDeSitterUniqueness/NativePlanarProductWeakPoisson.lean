/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialMeasure3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWeakPoissonHolder
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic

/-! # Planar weak Poisson estimates by a constant-coordinate product

A regular distribution in two variables tensored with the constant
function in a third variable satisfies the same Poisson equation in the
product domain. The ordinary Lebesgue proof uses actual compact test
slices, Fubini and zero integral of the extra second derivative. See
Friedlander--Joshi, Introduction to the Theory of Distributions, §4.3,
Theorem 4.3.3. The three-dimensional theorem then gives a genuine
planar C¹ representative by choosing an almost-everywhere good slice,
not by restricting an a.e. relation to a predetermined null plane.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private def planarProductJoin : (E₂×ℝ) →L[ℝ] E₃ :=
  ({toFun:=fun z=>WithLp.toLp 2 ![z.1 0,z.1 1,z.2]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro r x;ext i;fin_cases i <;> rfl}:(E₂×ℝ)→ₗ[ℝ]E₃).toContinuousLinearMap

private theorem split_join (p:E₂×ℝ):radialSplit (planarProductJoin p)=p:=by
  apply Prod.ext
  · ext i;fin_cases i <;> rfl
  · rfl

private theorem join_split (z:E₃):planarProductJoin (radialSplit z)=z:=by
  ext i
  fin_cases i <;> rfl

private def planarSplitEquiv:E₃≃ᵐ(E₂×ℝ) where
  toFun:=radialSplit
  invFun:=planarProductJoin
  left_inv:=join_split
  right_inv:=split_join
  measurable_toFun:=radialSplit.continuous.measurable
  measurable_invFun:=planarProductJoin.continuous.measurable

private theorem join_preserving:MeasurePreserving planarProductJoin
    ((volume:Measure E₂).prod (volume:Measure ℝ)) (volume:Measure E₃):=
  MeasurePreserving.symm planarSplitEquiv radialSplit_measurePreserving

private theorem join_norm_sq (p:E₂×ℝ):‖planarProductJoin p‖^2=‖p.1‖^2+p.2^2:=by
  have H:=radialSplit3_norm_sq (planarProductJoin p)
  have H1:radialProj (planarProductJoin p)=p.1:=congrArg Prod.fst (split_join p)
  have H2:planarProductJoin p 2=p.2:=rfl
  rw [H1,H2] at H
  exact H

private def planarIncl:E₂→L[ℝ]E₃:=
  planarProductJoin.comp ((ContinuousLinearMap.id ℝ E₂).prod (0:E₂→L[ℝ]ℝ))

private theorem incl_norm (x:E₂):‖planarIncl x‖=‖x‖:=by
  have H:=join_norm_sq (x,0)
  change ‖planarIncl x‖^2=‖x‖^2+(0:ℝ)^2 at H
  nlinarith [norm_nonneg (planarIncl x),norm_nonneg x]

private theorem incl_opNorm:‖planarIncl‖≤1:=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x=>by rw [incl_norm,one_mul]

private theorem join_planar_hasFDerivAt (t:ℝ)(x:E₂):
    HasFDerivAt (fun y:E₂=>planarProductJoin (y,t)) planarIncl x:=
  planarProductJoin.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))

private theorem planar_slice_partial {φ:E₃→ℝ}(hφ:ContDiff ℝ ∞ φ)(t:ℝ)(x:E₂)(i:Fin 2):
    partialDeriv i (fun y=>φ (planarProductJoin (y,t))) x=
      partialDeriv i.castSucc φ (planarProductJoin (x,t)):=by
  have H:=(hφ.differentiable (by simp) (planarProductJoin (x,t))).hasFDerivAt.comp x
    (join_planar_hasFDerivAt t x)
  have H':fderiv ℝ (fun y:E₂=>φ (planarProductJoin (y,t))) x=
      (fderiv ℝ φ (planarProductJoin (x,t))).comp planarIncl:=H.fderiv
  unfold partialDeriv
  rw [H',ContinuousLinearMap.comp_apply]
  congr 1
  ext j
  fin_cases i <;> fin_cases j <;> simp [planarIncl,planarProductJoin,stdBasis]

private theorem extra_slice_deriv {φ:E₃→ℝ}(hφ:ContDiff ℝ ∞ φ)(x:E₂)(t:ℝ):
    deriv (fun s=>φ (planarProductJoin (x,s))) t=
      partialDeriv (2:Fin 3) φ (planarProductJoin (x,t)):=by
  have Hd:=planarProductJoin.hasFDerivAt.comp t ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))
  have H:=(hφ.differentiable (by simp) (planarProductJoin (x,t))).hasFDerivAt.comp t Hd
  have H':fderiv ℝ (fun s:ℝ=>φ (planarProductJoin (x,s))) t=
      (fderiv ℝ φ (planarProductJoin (x,t))).comp
      (planarProductJoin.comp ((0:ℝ→L[ℝ]E₂).prod (ContinuousLinearMap.id ℝ ℝ))) := H.fderiv
  rw [←fderiv_apply_one_eq_deriv,H',ContinuousLinearMap.comp_apply]
  unfold partialDeriv
  congr 1
  ext i
  fin_cases i <;> simp [planarProductJoin,stdBasis]

private theorem product_laplacian_split {φ:E₃→ℝ}(hφ:ContDiff ℝ ∞ φ)(x:E₂)(t:ℝ):
    Δ φ (planarProductJoin (x,t))=
      Δ (fun y=>φ (planarProductJoin (y,t))) x+
      deriv (deriv (fun a=>φ (planarProductJoin (x,a)))) t:=by
  have hs:ContDiff ℝ ∞ (fun y:E₂=>φ (planarProductJoin (y,t))):=
    hφ.comp (planarProductJoin.contDiff.comp (contDiff_id.prodMk contDiff_const))
  rw [euclidean_laplacian_eq_sum hφ,euclidean_laplacian_eq_sum hs]
  have H(i:Fin 2):partialDeriv i (partialDeriv i (fun y=>φ (planarProductJoin (y,t)))) x=
      partialDeriv i.castSucc (partialDeriv i.castSucc φ) (planarProductJoin (x,t)):=by
    rw [show partialDeriv i (fun y=>φ (planarProductJoin (y,t)))=
      (fun y=>partialDeriv i.castSucc φ (planarProductJoin (y,t))) from
      funext fun y=>planar_slice_partial hφ t y i]
    exact planar_slice_partial (partialDeriv_smooth hφ i.castSucc) t x i
  have H2:deriv (deriv (fun a=>φ (planarProductJoin (x,a)))) t=
      partialDeriv (2:Fin 3) (partialDeriv (2:Fin 3) φ) (planarProductJoin (x,t)):=by
    rw [show deriv (fun a=>φ (planarProductJoin (x,a)))=
      (fun a=>partialDeriv (2:Fin 3) φ (planarProductJoin (x,a))) from
      funext fun a=>extra_slice_deriv hφ x a]
    exact extra_slice_deriv (partialDeriv_smooth hφ (2:Fin 3)) x t
  rw [Fin.sum_univ_three,Fin.sum_univ_two,H,H,H2]
  rfl

private theorem planar_slice_test {U:Set E₂}{V:Set E₃}{φ:E₃→ℝ}(hφ:IsSmoothTestOn V φ)
    (hsub:radialProj '' V⊆U)(t:ℝ):
    IsSmoothTestOn U (fun x=>φ (planarProductJoin (x,t))):=by
  let K:=radialProj '' tsupport φ
  have hK:IsCompact K:=hφ.2.1.isCompact.image radialProj.continuous
  have H:tsupport (fun x=>φ (planarProductJoin (x,t)))⊆K:=by
    apply closure_minimal _ hK.isClosed
    intro x hx
    refine ⟨planarProductJoin (x,t),subset_tsupport φ hx,?_⟩
    exact congrArg Prod.fst (split_join (x,t))
  exact ⟨hφ.1.comp (planarProductJoin.contDiff.comp (contDiff_id.prodMk contDiff_const)),
    hK.of_isClosed_subset isClosed_closure H,H.trans ((image_mono hφ.2.2).trans hsub)⟩

private theorem extra_slice_integral_zero {V:Set E₃}{φ:E₃→ℝ}(hφ:IsSmoothTestOn V φ)(x:E₂):
    (∫t:ℝ,deriv (deriv (fun a=>φ (planarProductJoin (x,a)))) t)=0:=by
  let ψ:=fun t=>φ (planarProductJoin (x,t))
  have hψ:ContDiff ℝ ∞ ψ:=hφ.1.comp (planarProductJoin.contDiff.comp (contDiff_const.prodMk contDiff_id))
  let K:=(fun z:E₃=>z 2) '' tsupport φ
  have hK:IsCompact K:=hφ.2.1.isCompact.image (EuclideanSpace.proj (2:Fin 3)).continuous
  have hs:tsupport ψ⊆K:=by
    apply closure_minimal _ hK.isClosed
    intro t ht
    exact ⟨planarProductJoin (x,t),subset_tsupport φ ht,congrArg Prod.snd (split_join (x,t))⟩
  have hc:HasCompactSupport ψ:=hK.of_isClosed_subset isClosed_closure hs
  have hc':HasCompactSupport (deriv ψ):=by
    simpa only [fderiv_apply_one_eq_deriv] using hc.fderiv_apply ℝ (1:ℝ)
  have hψ':ContDiff ℝ 1 (deriv ψ):=ContDiff.deriv' (hψ.of_le (by simp))
  have H:IsC1TestOn (univ:Set ℝ) (deriv ψ):=⟨hψ',hc',subset_univ _⟩
  simpa only [fderiv_apply_one_eq_deriv,ψ] using H.integral_fderiv_eq_zero (μ:=volume) (1:ℝ)

private theorem lift_product_memLp {U:Set E₂}{I:Set ℝ}(hU:MeasurableSet U)(hI:MeasurableSet I)
    [IsFiniteMeasure ((volume:Measure ℝ).restrict I)] {p:ℝ≥0∞}{f:E₂→ℝ}
    (hf:MemLp f p (volume.restrict U)):
    MemLp (fun z:E₃=>f (radialProj z)) p (volume.restrict (radialSplit ⁻¹' (U×ˢI))):=by
  have hUI:=hU.prod hI
  have hprod:MemLp (fun z:E₂×ℝ=>f z.1) p (((volume:Measure E₂).prod volume).restrict (U×ˢI)):=by
    rw [←Measure.prod_restrict]
    exact hf.comp_fst _
  have hg:MemLp ((U×ˢI).indicator (fun z:E₂×ℝ=>f z.1)) p ((volume:Measure E₂).prod volume):=
    (memLp_indicator_iff_restrict hUI.nullMeasurableSet).mpr hprod
  have hl:=hg.comp_measurePreserving radialSplit_measurePreserving
  apply (memLp_indicator_iff_restrict (hUI.preimage radialSplit.continuous.measurable).nullMeasurableSet).mp
  convert hl using 1
  ext z
  by_cases H:radialSplit z∈U×ˢI
  · rw [indicator_of_mem (show z∈radialSplit ⁻¹' (U×ˢI) from H),Function.comp_apply,indicator_of_mem H]
    rfl
  · rw [indicator_of_notMem (show z∉radialSplit ⁻¹' (U×ˢI) from H),Function.comp_apply,indicator_of_notMem H]

private theorem lift_product_integral {U:Set E₂}{I:Set ℝ}(hU:MeasurableSet U)(hI:MeasurableSet I)
    (g:E₂→ℝ):
    (∫z in radialSplit ⁻¹' (U×ˢI),g (radialProj z))=
      (∫x in U,g x)*volume.real I:=by
  have hUI:=hU.prod hI
  rw [←integral_indicator (hUI.preimage radialSplit.continuous.measurable)]
  have E:(radialSplit ⁻¹' (U×ˢI)).indicator (fun z:E₃=>g (radialProj z))=
      ((U×ˢI).indicator (fun p:E₂×ℝ=>g p.1))∘radialSplit:=by
    funext z
    by_cases H:radialSplit z∈U×ˢI
    · rw [indicator_of_mem (show z∈radialSplit ⁻¹' (U×ˢI) from H),Function.comp_apply,indicator_of_mem H]
      rfl
    · rw [indicator_of_notMem (show z∉radialSplit ⁻¹' (U×ˢI) from H),Function.comp_apply,indicator_of_notMem H]
  rw [E]
  change (∫z:E₃,(U×ˢI).indicator (fun p:E₂×ℝ=>g p.1) (radialSplit z))=_
  rw [radialSplit_measurePreserving.integral_comp planarSplitEquiv.measurableEmbedding,
    integral_indicator hUI,←Measure.prod_restrict]
  rw [show (fun p:E₂×ℝ=>g p.1)=(fun p=>g p.1*(1:ℝ)) from funext fun p=>(mul_one _).symm]
  have H:=integral_prod_mul (μ:=(volume:Measure E₂).restrict U)
    (ν:=(volume:Measure ℝ).restrict I) g (fun _ :ℝ=> (1:ℝ))
  change (∫p:E₂×ℝ,g p.1*1 ∂((volume.restrict U).prod (volume.restrict I)))=
    (∫x in U,g x)*(∫t in I,(1:ℝ)) at H
  rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,mul_one] at H
  exact H

private theorem planar_lift_weak {U:Set E₂}{V:Set E₃}(hV:MeasurableSet V)
    (hsub:radialProj '' V⊆U){u f:E₂→ℝ}
    (hu:IntegrableOn (fun z:E₃=>u (radialProj z)) V)
    (hf:IntegrableOn (fun z:E₃=>f (radialProj z)) V)
    (hweak:∀φ,IsSmoothTestOn U φ→(∫x,u x*Δ φ x)=∫x,f x*φ x):
    ∀φ,IsSmoothTestOn V φ→(∫z,u (radialProj z)*Δ φ z)=∫z,f (radialProj z)*φ z:=by
  intro φ hφ
  let φ2:=partialDeriv (2:Fin 3) (partialDeriv (2:Fin 3) φ)
  have hφ2:IsSmoothTestOn V φ2:=(hφ.partialDeriv_test (2:Fin 3)).partialDeriv_test (2:Fin 3)
  have hφL:=euclidean_laplacian_test hφ
  have hA:=local_test_mul_integrable hV hu hφL
  have hB:=local_test_mul_integrable hV hu hφ2
  have hF:=local_test_mul_integrable hV hf hφ
  let F:=fun p:E₂×ℝ=>f p.1*φ (planarProductJoin p)
  let A:=fun p:E₂×ℝ=>u p.1*Δ φ (planarProductJoin p)
  let B:=fun p:E₂×ℝ=>u p.1*φ2 (planarProductJoin p)
  have hj(p:E₂×ℝ):radialProj (planarProductJoin p)=p.1:=congrArg Prod.fst (split_join p)
  have hAI:Integrable A ((volume:Measure E₂).prod volume):=by
    have H:=join_preserving.integrable_comp_of_integrable hA
    simpa only [Function.comp_def,hj,A] using H
  have hBI:Integrable B ((volume:Measure E₂).prod volume):=by
    have H:=join_preserving.integrable_comp_of_integrable hB
    simpa only [Function.comp_def,hj,B] using H
  have hFI:Integrable F ((volume:Measure E₂).prod volume):=by
    have H:=join_preserving.integrable_comp_of_integrable hF
    simpa only [Function.comp_def,hj,F] using H
  have H_A:(∫p,A p ∂((volume:Measure E₂).prod volume))=∫z,u (radialProj z)*Δ φ z:=by
    have H:=join_preserving.integral_comp planarSplitEquiv.symm.measurableEmbedding
      (fun z:E₃=>u (radialProj z)*Δ φ z)
    simpa only [Function.comp_def,hj,A] using H
  have H_F:(∫p,F p ∂((volume:Measure E₂).prod volume))=∫z,f (radialProj z)*φ z:=by
    have H:=join_preserving.integral_comp planarSplitEquiv.symm.measurableEmbedding
      (fun z:E₃=>f (radialProj z)*φ z)
    simpa only [Function.comp_def,hj,F] using H
  have H_B0:(∫p,B p ∂((volume:Measure E₂).prod volume))=0:=by
    rw [integral_prod B hBI]
    have E(x:E₂):(∫t:ℝ,B (x,t))=0:=by
      change (∫t:ℝ,u x*φ2 (planarProductJoin (x,t)))=0
      rw [integral_const_mul]
      have E2(t:ℝ):φ2 (planarProductJoin (x,t))=deriv (deriv (fun a=>φ (planarProductJoin (x,a)))) t:=by
        rw [show deriv (fun a=>φ (planarProductJoin (x,a)))=
          (fun a=>partialDeriv (2:Fin 3) φ (planarProductJoin (x,a))) from
          funext fun a=>extra_slice_deriv hφ.1 x a]
        exact (extra_slice_deriv (partialDeriv_smooth hφ.1 (2:Fin 3)) x t).symm
      simp_rw [E2]
      rw [extra_slice_integral_zero hφ x,mul_zero]
    simp [E]
  have H_AB:(∫p,A p-B p ∂((volume:Measure E₂).prod volume))=
      ∫p,F p ∂((volume:Measure E₂).prod volume):=by
    change (∫p,(A-B) p ∂((volume:Measure E₂).prod volume))=_
    rw [integral_prod_symm _ (hAI.sub hBI),integral_prod_symm F hFI]
    apply integral_congr_ae
    filter_upwards with t
    have E(x:E₂):A (x,t)-B (x,t)=u x*Δ (fun y=>φ (planarProductJoin (y,t))) x:=by
      unfold A B
      rw [product_laplacian_split hφ.1 x t]
      have H2:deriv (deriv (fun a=>φ (planarProductJoin (x,a)))) t=φ2 (planarProductJoin (x,t)):=by
        rw [show deriv (fun a=>φ (planarProductJoin (x,a)))=
          (fun a=>partialDeriv (2:Fin 3) φ (planarProductJoin (x,a))) from
          funext fun a=>extra_slice_deriv hφ.1 x a]
        exact extra_slice_deriv (partialDeriv_smooth hφ.1 (2:Fin 3)) x t
      rw [H2]
      ring
    change (∫x:E₂,A (x,t)-B (x,t))=∫x:E₂,F (x,t)
    simp_rw [E]
    exact hweak _ (planar_slice_test hφ hsub t)
  have Hsub:=integral_sub hAI hBI
  change (∫p,(A-B) p ∂((volume:Measure E₂).prod volume))=_ at H_AB
  change (∫p,(A-B) p ∂((volume:Measure E₂).prod volume))=
    (∫p,A p ∂((volume:Measure E₂).prod volume))-(∫p,B p ∂((volume:Measure E₂).prod volume)) at Hsub
  rw [Hsub,H_B0,sub_zero] at H_AB
  rw [←H_A,←H_F]
  exact H_AB

/-- Planar fixed-radius weak Poisson regularity via the actual
three-dimensional product. No continuity of the original solution is
required. The C¹ representative agrees almost everywhere on B(c,3R/4);
its value, gradient and full exponent 1−3/p Hölder derivative have a
uniform bound on the closed B(c,R/2). On any open subset where the
original scalar is continuous, actual pointwise and derivative agreement
follow; this is not a claim of continuity across a removed axis. -/
theorem planar_weak_poisson_C1_holder_uniform {p q R M P J:ℝ}
    (hp:3<p)(hpq:p.HolderConjugate q)(hR:0<R)(hM:0≤M)(hP:0≤P)(hJ:0≤J):
    ∃C:ℝ≥0,∀(c:E₂)(u f:E₂→ℝ),
      IntegrableOn u (ball c (8*R))→IntegrableOn f (ball c (8*R))→
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball c (8*R)))→
      (∫x in ball c (8*R),|u x|)≤M→
      (∫x in ball c (8*R),|f x| ^p)^(1/p)≤P→
      (∫x in ball c (8*R),|f x|)≤J→
      (∀φ,IsSmoothTestOn (ball c (8*R)) φ→(∫x,u x*Δ φ x)=∫x,f x*φ x)→
      ∃v:E₂→ℝ,ContDiff ℝ 1 v∧u=ᵐ[volume.restrict (ball c (3*R/4))]v∧
        (∀x∈closedBall c (R/2),‖v x‖≤(C:ℝ)∧‖fderiv ℝ v x‖≤(C:ℝ))∧
        HolderOnWith C (Real.toNNReal (1-3/p)) (fderiv ℝ v) (closedBall c (R/2))∧
        (∀O:Set E₂,IsOpen O→O⊆ball c (3*R/4)→ContinuousOn u O→
          EqOn u v O∧ContDiffOn ℝ 1 u O∧∀x∈O,fderiv ℝ u x=fderiv ℝ v x):=by
  let M3:=16*R*M
  let P3:ℝ:=(16*R)^(1/p)*P
  let J3:=16*R*J
  obtain ⟨C,hC⟩:=weak_poisson_local_C1_holder_uniform (n:=3) (by norm_num:3≤3)
    (by simpa using hp) hpq hR (M:=M3) (P:=P3) (J:=J3)
    (by positivity) (by positivity) (by positivity)
  refine ⟨C,?_⟩
  intro c u f hu hfI hf hM0 hP0 hJ0 hweak
  let U:=ball c (8*R)
  let I:=Ioo (-8*R) (8*R)
  let Z:=radialSplit ⁻¹' (U×ˢI)
  let c3:=planarProductJoin (c,0)
  let B:=ball c3 (8*R)
  have hBZ:B⊆Z:=by
    intro z hz
    have H:=radialSplit3_norm_sq (z-c3)
    have H1:radialProj (z-c3)=radialProj z-c:=by
      rw [map_sub];congr 1;exact congrArg Prod.fst (split_join (c,0))
    have H2:(z-c3) 2=z 2:=by
      change z 2-c3 2=z 2
      rw [show c3 2=0 from congrArg Prod.snd (split_join (c,0)),sub_zero]
    rw [H1,H2] at H
    have hz' :‖z-c3‖<8*R:=mem_ball.mp hz
    have H3:‖radialProj z-c‖<8*R:=by nlinarith [sq_nonneg (z 2),norm_nonneg (radialProj z-c),norm_nonneg (z-c3)]
    have H4:|z 2|<8*R:=by nlinarith [sq_abs (z 2),sq_nonneg ‖radialProj z-c‖,abs_nonneg (z 2),norm_nonneg (z-c3)]
    refine ⟨mem_ball.mpr H3,?_⟩
    change z 2∈Ioo (-8*R) (8*R)
    simpa only [mem_Ioo,neg_mul] using abs_lt.mp H4
  have hI:MeasurableSet I:=measurableSet_Ioo
  have hU:MeasurableSet U:=measurableSet_ball
  let :IsFiniteMeasure ((volume:Measure ℝ).restrict I):=⟨by simp [I,Real.volume_Ioo]⟩
  have hIlen:volume.real I=16*R:=by
    rw [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)]
    ring
  have huZ:IntegrableOn (fun z:E₃=>u (radialProj z)) Z:=
    memLp_one_iff_integrable.mp (lift_product_memLp hU hI (memLp_one_iff_integrable.mpr hu))
  have hfZ:IntegrableOn (fun z:E₃=>f (radialProj z)) Z:=
    memLp_one_iff_integrable.mp (lift_product_memLp hU hI (memLp_one_iff_integrable.mpr hfI))
  have hfpZ:=lift_product_memLp hU hI hf
  have huB:=huZ.mono_set hBZ
  have hfB:=hfZ.mono_set hBZ
  have hfpB:=hfpZ.mono_measure (Measure.restrict_mono hBZ le_rfl)
  have hM3:(∫z in B,|u (radialProj z)|)≤M3:=by
    have H:=setIntegral_mono_set huZ.abs (Eventually.of_forall fun _=>abs_nonneg _) hBZ.eventuallySubset
    change (∫z in B,|u (radialProj z)|)≤∫z in Z,|u (radialProj z)| at H
    rw [lift_product_integral hU hI (fun x=>|u x|),hIlen] at H
    exact H.trans (by dsimp [M3];rw [mul_comm];exact mul_le_mul_of_nonneg_left hM0 (by positivity))
  have hJ3:(∫z in B,|f (radialProj z)|)≤J3:=by
    have H:=setIntegral_mono_set hfZ.abs (Eventually.of_forall fun _=>abs_nonneg _) hBZ.eventuallySubset
    change (∫z in B,|f (radialProj z)|)≤∫z in Z,|f (radialProj z)| at H
    rw [lift_product_integral hU hI (fun x=>|f x|),hIlen] at H
    exact H.trans (by dsimp [J3];rw [mul_comm];exact mul_le_mul_of_nonneg_left hJ0 (by positivity))
  have hpowI:IntegrableOn (fun z:E₃=>|f (radialProj z)| ^p) Z:=by
    have H:=(integrable_norm_rpow_iff hfpZ.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top).mpr hfpZ
    simpa only [IntegrableOn,Z,ENNReal.toReal_ofReal hpq.pos.le,Real.norm_eq_abs] using H
  have hP3:(∫z in B,|f (radialProj z)| ^p)^(1/p)≤P3:=by
    have H:=setIntegral_mono_set hpowI (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _) hBZ.eventuallySubset
    change (∫z in B,|f (radialProj z)| ^p)≤∫z in Z,|f (radialProj z)| ^p at H
    rw [lift_product_integral hU hI (fun x=>|f x| ^p),hIlen] at H
    have ha:0≤∫z in B,|f (radialProj z)| ^p:=integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _
    have hb:0≤∫x in U,|f x| ^p:=integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _
    have H0:=Real.rpow_le_rpow ha H (by positivity:0≤1/p)
    rw [Real.mul_rpow hb (by positivity:0≤16*R),mul_comm] at H0
    exact H0.trans (mul_le_mul_of_nonneg_left hP0 (by positivity))
  have hsub:radialProj '' B⊆U:=by
    rintro x ⟨z,hz,rfl⟩
    exact (hBZ hz).1
  have hweak3:=planar_lift_weak measurableSet_ball hsub huB hfB hweak
  obtain ⟨v3,hv3,hAE,hBd,hHolder⟩:=hC c3 (fun z=>u (radialProj z)) (fun z=>f (radialProj z))
    huB hfB hfpB hM3 hP3 hJ3 hweak3
  let D:=ball c (3*R/4)
  let T:=Ioo (-R/2) (R/2)
  have hfit(p:E₂×ℝ)(hpD:p.1∈D)(hpT:p.2∈T):planarProductJoin p∈ball c3 R:=by
    rw [mem_ball,dist_eq_norm,←map_sub]
    have H:=join_norm_sq (p-(c,0))
    have H1:‖p.1-c‖<3*R/4:=mem_ball.mp hpD
    have H2:|p.2|<R/2:=abs_lt.mpr (by simpa only [T,mem_Ioo,neg_div] using hpT)
    rw [Prod.fst_sub,Prod.snd_sub] at H
    change ‖planarProductJoin (p-(c,0))‖^2=‖p.1-c‖^2+(p.2-0)^2 at H
    rw [sub_zero] at H
    have H1sq:‖p.1-c‖^2<(3*R/4)^2:=by
      nlinarith [mul_pos (sub_pos.mpr H1) (show 0<3*R/4+‖p.1-c‖ by positivity)]
    have H2sq:p.2^2<(R/2)^2:=by
      nlinarith [sq_abs p.2,mul_pos (sub_pos.mpr H2) (show 0<R/2+|p.2| by positivity)]
    by_contra! Hbad
    have HbadSq:R^2≤‖planarProductJoin (p-(c,0))‖^2:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr Hbad)
        (show 0≤‖planarProductJoin (p-(c,0))‖+R by positivity)]
    nlinarith [sq_nonneg R]
  have hAEglob:∀ᵐ z∂volume,z∈ball c3 R→u (radialProj z)=v3 z:=
    (ae_restrict_iff' measurableSet_ball).mp hAE
  have hAEp:∀ᵐ p∂((volume:Measure E₂).prod volume),
      planarProductJoin p∈ball c3 R→u (radialProj (planarProductJoin p))=v3 (planarProductJoin p):=
    join_preserving.quasiMeasurePreserving.ae hAEglob
  have hAEc:∀ᵐ p∂(((volume:Measure E₂).prod volume).restrict (D×ˢT)),
      u p.1=v3 (planarProductJoin p):=by
    filter_upwards [ae_restrict_of_ae hAEp,ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioo)] with p h1 h2
    have H:=h1 (hfit p h2.1 h2.2)
    simpa only [show radialProj (planarProductJoin p)=p.1 from congrArg Prod.fst (split_join p)] using H
  rw [←Measure.prod_restrict] at hAEc
  have Hswap:∀ᵐ p∂((volume.restrict T).prod (volume.restrict D)),
      u p.2=v3 (planarProductJoin (p.2,p.1)):=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hAEc
  have Hslice:=Measure.ae_ae_of_ae_prod Hswap
  have hTpos:volume T≠0:=by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  let :NeZero ((volume:Measure ℝ) T):=⟨hTpos⟩
  let :NeZero ((volume:Measure ℝ).restrict T):=inferInstance
  obtain ⟨t,ht,htAE⟩:=((ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo).and Hslice).exists
  let v:=fun x=>v3 (planarProductJoin (x,t))
  have hv:ContDiff ℝ 1 v:=
    hv3.comp (planarProductJoin.contDiff.comp (contDiff_id.prodMk contDiff_const))
  have hvAE:u=ᵐ[volume.restrict D]v:=htAE
  have hvD(x:E₂):fderiv ℝ v x=(fderiv ℝ v3 (planarProductJoin (x,t))).comp planarIncl:=
    ((hv3.differentiable one_ne_zero (planarProductJoin (x,t))).hasFDerivAt.comp x
      (join_planar_hasFDerivAt t x)).fderiv
  have hfit2(x:E₂)(hx:x∈closedBall c (R/2)):planarProductJoin (x,t)∈closedBall c3 R:=
    ball_subset_closedBall (hfit (x,t) (by
      rw [mem_ball];linarith [mem_closedBall.mp hx]) ht)
  have hvBd:∀x∈closedBall c (R/2),‖v x‖≤(C:ℝ)∧‖fderiv ℝ v x‖≤(C:ℝ):=by
    intro x hx
    have H:=hBd _ (hfit2 x hx)
    refine ⟨H.1,?_⟩
    rw [hvD]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul H.2 incl_opNorm (norm_nonneg _) C.coe_nonneg).trans_eq (mul_one _))
  have hvHolder:HolderOnWith C (Real.toNNReal (1-3/p)) (fderiv ℝ v) (closedBall c (R/2)):=by
    intro x hx y hy
    have H:=hHolder.dist_le (hfit2 x hx) (hfit2 y hy)
    have Hdist:dist (planarProductJoin (x,t)) (planarProductJoin (y,t))=dist x y:=by
      rw [dist_eq_norm,dist_eq_norm,←map_sub]
      rw [show ((x,t)-(y,t))=(x-y,0) by ext <;> simp]
      change ‖planarIncl (x-y)‖=_
      exact incl_norm _
    rw [Hdist,dist_eq_norm] at H
    have H0:dist (fderiv ℝ v x) (fderiv ℝ v y)≤(C:ℝ)*(dist x y)^(Real.toNNReal (1-3/p):ℝ):=by
      rw [dist_eq_norm,hvD,hvD,←ContinuousLinearMap.sub_comp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left incl_opNorm (norm_nonneg _)).trans
          (by simpa only [mul_one,Nat.cast_ofNat] using H))
    rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ (Real.toNNReal (1-3/p)).coe_nonneg,
      ←ENNReal.coe_mul,ENNReal.coe_le_coe]
    exact_mod_cast H0
  refine ⟨v,hv,hvAE,hvBd,hvHolder,?_⟩
  intro O hO hOD huO
  have hAEo:=ae_restrict_of_ae_restrict_of_subset hOD hvAE
  have he:=Measure.eqOn_open_of_ae_eq hAEo hO huO hv.continuous.continuousOn
  refine ⟨he,hv.contDiffOn.congr (fun x hx=>he hx),?_⟩
  intro x hx
  have hm:∀ᶠ y in 𝓝 x,y∈O:=hO.mem_nhds hx
  have hEq:u=ᶠ[𝓝 x]v:=hm.mono (fun y hy=>he hy)
  exact hEq.fderiv_eq

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
