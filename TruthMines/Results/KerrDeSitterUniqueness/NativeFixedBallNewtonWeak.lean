/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLiftedNewtonPotentialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialC1
import Mathlib.Tactic

/-! # Distributional identities for fixed-ball Newton potentials

The gradient-kernel identity is the actual derivative of the previously
proved scalar fundamental-solution identity applied to a smooth compact
test. Ordinary Fubini against an integrable vector source then gives the
divergence identity, with the negative test-gradient sign. Localization
is by the literal fixed source ball.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- Differentiating the true fundamental-solution identity at the source
point gives the gradient distribution identity against the test Laplacian. -/
theorem gamma_gradient_distribution_identity_at {n:ℕ}(hn:3≤n)
    (c v:Euclidean n)(φ:Euclidean n→ℝ)(hφ:ContDiff ℝ ∞ φ)(hφc:HasCompactSupport φ):
    Integrable (fun x=>fderiv ℝ (gamma n) (x-c) v*Δ φ x)∧
    (∫ x,fderiv ℝ (gamma n) (x-c) v*Δ φ x)=-fderiv ℝ φ c v:=by
  let P:ℝ:=(n:ℝ)+1
  let Q:=P/(P-1)
  have hn':(3:ℝ)≤n:=by exact_mod_cast hn
  have hP:1<P:=by dsimp[P];linarith
  have hpq:P.HolderConjugate Q:=(Real.holderConjugate_iff_eq_conjExponent hP).2 rfl
  have hT:IsSmoothTestOn (univ:Set (Euclidean n)) φ:=⟨hφ,hφc,subset_univ _⟩
  have hL:=euclidean_laplacian_test hT
  have hI:Integrable (Δ φ):=hL.1.continuous.integrable_of_hasCompactSupport hL.2.1
  have hLp:MemLp (Δ φ) (ENNReal.ofReal P) volume:=hL.1.continuous.memLp_of_hasCompactSupport hL.2.1
  have hconv:=gamma_convolution_C1 hn (show (n:ℝ)<P by dsimp[P];linarith) hpq hLp hI
  have hU:euclideanConvolution (Δ φ) (gamma n)=φ:=by
    funext y
    rw [euclideanConvolution_eq]
    have hEq:(∫ x,gamma n (x-y)*Δ φ x)=φ y:=(gamma_distribution_identity_at hn y φ hφ hφc).2
    rw [←hEq]
    apply integral_congr_ae
    filter_upwards with x
    change Δ φ x*gamma n (y-x)=gamma n (x-y)*Δ φ x
    rw [gamma_eq,gamma_eq,norm_sub_rev y x,mul_comm]
  have hD:=hconv.2.2.2
  change fderiv ℝ (euclideanConvolution (Δ φ) (gamma n))=
    euclideanConvolution (Δ φ) (fderiv ℝ (gamma n)) at hD
  rw [hU] at hD
  have hDc:=congrArg (fun A:Euclidean n→L[ℝ]ℝ=>A v) (congrFun hD c)
  change fderiv ℝ φ c v=(∫x,Δ φ x • fderiv ℝ (gamma n) (c-x)) v at hDc
  have hG:=hconv.2.1 c
  rw [ContinuousLinearMap.integral_apply hG] at hDc
  have hGi:=hG.apply_continuousLinearMap v
  let :Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  let :Nontrivial (Euclidean n):=inferInstance
  have hodd(z:Euclidean n)(hz:z≠0):
      fderiv ℝ (gamma n) (-z)= - fderiv ℝ (gamma n) z:=by
    rw [gamma_fderiv hn (neg_ne_zero.mpr hz),gamma_fderiv hn hz,
      radialWeight_eq,radialWeight_eq,norm_neg,map_neg,smul_neg]
  have he:(fun x=>(-(Δ φ x • fderiv ℝ (gamma n) (c-x)) v))=ᵐ[volume]
      (fun x=>fderiv ℝ (gamma n) (x-c) v*Δ φ x):=by
    filter_upwards [(volume:Measure (Euclidean n)).ae_ne c] with x hx
    rw [show c-x= -(x-c) by abel,hodd _ (sub_ne_zero.mpr hx)]
    simp only [neg_apply,smul_apply,smul_eq_mul]
    ring
  refine ⟨(hGi.neg.congr he),?_⟩
  rw [←integral_congr_ae he,integral_neg,←hDc]

/-- Ordinary Fubini for the actual gradient-kernel convolution. Only L1
of the vector source is needed for this compact-test identity; every
integrable fiber in the interior ball has already been proved separately. -/
theorem gamma_divergence_convolution_weak {n:ℕ}(hn:3≤n)
    (F:Euclidean n→Euclidean n)(hF:Measurable F)(hFI:Integrable F)
    (φ:Euclidean n→ℝ)(hφ:ContDiff ℝ ∞ φ)(hφc:HasCompactSupport φ):
    let N:=fun x=>∫ y,fderiv ℝ (gamma n) (x-y) (F y)
    Integrable (fun x=>N x*Δ φ x)∧
      (∫ x,N x*Δ φ x)=-∫ y,fderiv ℝ φ y (F y):=by
  let E:=Euclidean n
  let K:=fderiv ℝ (gamma n)
  have hKm:Measurable K:=measurable_fderiv ℝ (gamma n)
  have hT:IsSmoothTestOn (univ:Set E) φ:=⟨hφ,hφc,subset_univ _⟩
  have hL:=euclidean_laplacian_test hT
  have hLc:=hL.1.continuous
  have hLi:Integrable (Δ φ):=hLc.integrable_of_hasCompactSupport hL.2.1
  obtain ⟨M,hM⟩:=hL.2.1.isCompact.exists_bound_of_continuousOn hLc.continuousOn
  have hb(x:E):|Δ φ x|≤max M 0:=by
    by_cases hx:x∈tsupport (Δ φ)
    · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero];positivity
  let k:E→ℝ:=(ball (0:E) 1).indicator (fun x=>‖K x‖)
  let A:ℝ:=(euclideanSurfaceMass n)⁻¹
  have hA:0≤A:=inv_nonneg.mpr (euclideanSurfaceMass_pos (n:=n) (by omega)).le
  have hk:Integrable k:=
    (integrable_indicator_iff measurableSet_ball).mpr
    (((gamma_fderiv_locallyIntegrable hn).integrableOn_isCompact (isCompact_closedBall _ 1)).mono_set ball_subset_closedBall).norm
  have hk0(x:E):0≤k x:=by by_cases hx:x∈ball (0:E) 1 <;> simp [k,hx]
  have hkbd(x:E):‖K x‖≤k x+A:=by
    by_cases hx:x∈ball (0:E) 1
    · rw [show k x=‖K x‖ from indicator_of_mem hx _];linarith
    · have hR:1≤‖x‖:=le_of_not_gt fun h=>hx (mem_ball_zero_iff.mpr h)
      have hx0:x≠0:=norm_pos_iff.mp (zero_lt_one.trans_le hR)
      rw [show k x=0 from indicator_of_notMem hx _,zero_add,gamma_fderiv_norm hn hx0,div_eq_mul_inv]
      have hN:(3:ℝ)≤n:=by exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hR (show (1:ℝ)-n≤0 by linarith))
        hA).trans_eq (one_mul _)
  have hsI(y:E):Integrable (fun x=>k (x-y)):=by
    have hmp:=measurePreserving_add_right (volume:Measure E) (-y)
    have H:Integrable (fun x=>k (x+(-y))):=(hmp.integrable_comp_emb (Homeomorph.addRight (-y)).measurableEmbedding).mpr hk
    simpa only [sub_eq_add_neg] using H
  have hsE(y:E):(∫x,k (x-y))=∫x,k x:=by
    have H:=(measurePreserving_add_right (volume:Measure E) (-y)).integral_comp
      (Homeomorph.addRight (-y)).measurableEmbedding k
    simpa only [Function.comp_apply,sub_eq_add_neg] using H
  let B:=max M 0*(∫x,k x)+A*(∫x,|Δ φ x|)
  let L:=fun y x:E=>max M 0*k (x-y)+A*|Δ φ x|
  have hLI(y:E):Integrable (L y):=((hsI y).const_mul (max M 0)).add (hLi.abs.const_mul A)
  have hLE(y:E):(∫x,L y x)=B:=by
    unfold L B
    rw [integral_add ((hsI y).const_mul (max M 0)) (hLi.abs.const_mul A),integral_const_mul,hsE,integral_const_mul]
  let J:=fun p:E×E=>K (p.2-p.1) (F p.1)*Δ φ p.2
  have hEval:Continuous (fun z:(E→L[ℝ]ℝ)×E=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  have hJm:Measurable J:=
    (hEval.measurable.comp ((hKm.comp (measurable_snd.sub measurable_fst)).prodMk (hF.comp measurable_fst))).mul
      (hLc.measurable.comp measurable_snd)
  have hDom(y x:E):‖J (y,x)‖≤‖F y‖*L y x:=by
    change |K (x-y) (F y)*Δ φ x|≤_
    rw [abs_mul]
    have hA':|K (x-y) (F y)|≤‖K (x-y)‖*‖F y‖:=by
      simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (K (x-y)) (F y)
    calc
      _≤(‖K (x-y)‖*‖F y‖)*|Δ φ x|:=mul_le_mul_of_nonneg_right hA' (abs_nonneg _)
      _≤((k (x-y)+A)*‖F y‖)*|Δ φ x|:=by gcongr;exact hkbd _
      _=‖F y‖*(k (x-y)*|Δ φ x|+A*|Δ φ x|):=by ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        unfold L
        exact add_le_add ((mul_le_mul_of_nonneg_left (hb x) (hk0 _)).trans_eq (by ring)) le_rfl
  have hSlice(y:E):Integrable (fun x=>J (y,x)):=
    ((hLI y).const_mul ‖F y‖).mono' (hJm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hDom y))
  have hMass(y:E):(∫x,‖J (y,x)‖)≤B*‖F y‖:=by
    calc
      _≤∫ x,‖F y‖*L y x:=integral_mono (hSlice y).norm ((hLI y).const_mul _) (hDom y)
      _=_:=by rw [integral_const_mul,hLE,mul_comm]
  have hJI:Integrable J ((volume:Measure E).prod volume):=by
    apply (integrable_prod_iff hJm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hSlice,?_⟩
    apply (hFI.norm.const_mul B).mono' hJm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
    exact hMass y
  have hJx:(fun x=>∫y,J (y,x))=fun x=>(∫ y,K (x-y) (F y))*Δ φ x:=by
    funext x
    rw [←integral_mul_const]
  have hJy:(fun y=>∫x,J (y,x))=fun y=>-fderiv ℝ φ y (F y):=by
    funext y
    exact (gamma_gradient_distribution_identity_at hn y (F y) φ hφ hφc).2
  refine ⟨hJx ▸ hJI.integral_prod_right,?_⟩
  rw [←hJx,←integral_neg,←hJy,integral_integral_swap (f:=fun y x=>J (y,x)) hJI]

/-- The scalar identity for the actual fixed-ball source cutoff. -/
theorem fixedBall_gamma_weak {n:ℕ}(hn:3≤n)(c:Euclidean n)(R:ℝ)
    (g:Euclidean n→ℝ)(hg:IntegrableOn g (ball c R))
    (φ:Euclidean n→ℝ)(hφ:ContDiff ℝ ∞ φ)(hφc:HasCompactSupport φ):
    let N:=fun x=>∫ y in ball c R,gamma n (x-y)*g y
    Integrable (fun x=>N x*Δ φ x)∧
      (∫ x,N x*Δ φ x)=∫ y in ball c R,g y*φ y:=by
  let g0:=(ball c R).indicator g
  have hI:Integrable g0:=(integrable_indicator_iff measurableSet_ball).mpr hg
  have H:=gamma_convolution_weak hn hI φ hφ hφc
  have hEq(x:Euclidean n):euclideanConvolution g0 (gamma n) x=∫ y in ball c R,gamma n (x-y)*g y:=by
    rw [euclideanConvolution_eq,←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy:y∈ball c R <;> simp [g0,hy,mul_comm]
  have hEq':(∫y,g0 y*φ y)=∫ y in ball c R,g y*φ y:=by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy:y∈ball c R <;> simp [g0,hy]
  simp_rw [hEq,hEq'] at H
  exact H

/-- The divergence identity for the literal fixed-ball vector cutoff. -/
theorem fixedBall_gamma_divergence_weak {n:ℕ}(hn:3≤n)(c:Euclidean n)(R:ℝ)
    (F:Euclidean n→Euclidean n)(hF:Measurable F)(hFI:IntegrableOn F (ball c R))
    (φ:Euclidean n→ℝ)(hφ:ContDiff ℝ ∞ φ)(hφc:HasCompactSupport φ):
    let N:=fun x=>∫ y in ball c R,fderiv ℝ (gamma n) (x-y) (F y)
    Integrable (fun x=>N x*Δ φ x)∧
      (∫ x,N x*Δ φ x)=-∫ y in ball c R,fderiv ℝ φ y (F y):=by
  let F0:=(ball c R).indicator F
  have hFI':Integrable F0:=(integrable_indicator_iff measurableSet_ball).mpr hFI
  have H:=gamma_divergence_convolution_weak hn F0 (hF.indicator measurableSet_ball) hFI' φ hφ hφc
  have hEq(x:Euclidean n):(∫ y,fderiv ℝ (gamma n) (x-y) (F0 y))=
      ∫ y in ball c R,fderiv ℝ (gamma n) (x-y) (F y):=by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy:y∈ball c R <;> simp [F0,hy]
  have hEq':(∫ y,fderiv ℝ φ y (F0 y))=∫ y in ball c R,fderiv ℝ φ y (F y):=by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy:y∈ball c R <;> simp [F0,hy]
  simp_rw [hEq,hEq'] at H
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
