/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenLocalBall
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import Mathlib.Tactic

/-! # The unweighted ball-center gradient estimate

Localize the actual Poisson source, use the literal Newton-gradient
convolution, and reproduce the weak harmonic difference by a compact
normalized radial kernel. The harmonic difference's L¹ norm is
controlled by Tonelli integration of the true Newton kernel. All
constants in the unit-ball estimate are chosen before the field.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

private theorem truncatedPower_integrable {b:ℝ}(hn:0<n)(hb:0<(n:ℝ)+b){R:ℝ}(hR:0<R):
    IntegrableOn (fun x:Euclidean n=>‖x‖^b) (ball 0 R):=by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nontrivial (Euclidean n) := inferInstance
  have H:Integrable (radialPower (n:=n) (Ioo 0 R) b):=(radialPower_inner hn hR hb).1
  apply H.integrableOn.congr
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure (Euclidean n))) measurableSet_ball,
    ae_restrict_of_ae ((volume:Measure (Euclidean n)).ae_ne 0)] with x hx hx0
  unfold radialPower
  exact (indicator_of_mem (show ‖x‖∈Ioo 0 R from
    ⟨norm_pos_iff.mpr hx0,mem_ball_zero_iff.mp hx⟩) _)

private theorem gamma_unit_L1_bound (hn:3≤n):
    ∃C≥0,∀ f:Euclidean n→ℝ,Integrable f→
      (∀x∉ball 0 1,f x=0)→
      (∀x,Integrable (fun y=>f y • gamma n (x-y)))→
      IntegrableOn (euclideanConvolution f (gamma n)) (ball 0 (1/4))→
      (∫ x in ball (0:Euclidean n) (1/4),|euclideanConvolution f (gamma n) x|)≤
        C*(∫ y,|f y|):=by
  let K:Euclidean n→ℝ:=(ball (0:Euclidean n) 2).indicator (fun x=>|gamma n x|)
  have hK:Integrable K:=(integrable_indicator_iff measurableSet_ball).mpr
    (((gamma_locallyIntegrable hn).integrableOn_isCompact (isCompact_closedBall _ 2)).mono_set ball_subset_closedBall).abs
  have hK0(x:Euclidean n):0≤K x:=by
    unfold K
    by_cases hx:x∈ball (0:Euclidean n) 2 <;> simp [hx,abs_nonneg]
  let C:=∫ x,K x
  have hC:0≤C:=integral_nonneg hK0
  refine ⟨C,hC,?_⟩
  intro f hf hsupport _hConv hNI
  let U:=ball (0:Euclidean n) (1/4)
  let F:=fun z:Euclidean n×Euclidean n=>|f z.1| *K (z.2-z.1)
  have hkI(y:Euclidean n):Integrable (fun x=>K (x-y)):=by
    simpa only [Function.comp_def,Function.comp_apply,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure (Euclidean n)) (-y)).integrable_comp_of_integrable hK
  have hkE(y:Euclidean n):(∫ x,K (x-y))=C:=by
    unfold C
    simpa only [Function.comp_def,Function.comp_apply,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure (Euclidean n)) (-y)).integral_comp
        (Homeomorph.addRight (-y)).measurableEmbedding K
  have F0(z:Euclidean n×Euclidean n):0≤F z:=mul_nonneg (abs_nonneg _) (hK0 _)
  have hFa:AEStronglyMeasurable F (volume.prod volume):=
    (by simpa only [Real.norm_eq_abs] using hf.aestronglyMeasurable.comp_fst.norm : AEStronglyMeasurable (fun z : Euclidean n × Euclidean n => |f z.1|) (volume.prod volume)).mul
      (by
        have hKm:Measurable K:=by unfold K;exact
          (show Measurable (fun x=>|gamma n x|) by simpa only [Real.norm_eq_abs] using (show Measurable (gamma n) by unfold gamma;fun_prop).norm).indicator measurableSet_ball
        exact (hKm.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable)
  have hFi:Integrable F (volume.prod volume):=by
    rw [integrable_prod_iff hFa]
    refine ⟨Eventually.of_forall (fun y=>?_ ),?_⟩
    · change Integrable (fun x=>|f y| * K (x-y))
      exact (hkI y).const_mul _
    have E:(fun y=>∫ x,‖F (y,x)‖)=fun y=>|f y| *C:=by
      funext y
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (F0 _),F,integral_const_mul,hkE]
    rw [E]
    exact hf.abs.mul_const C
  have hFiR:Integrable (fun x=>∫ y,F (y,x)):=hFi.integral_prod_right
  have hpt(x:Euclidean n)(hx:x∈U):
      |euclideanConvolution f (gamma n) x|≤∫ y,F (y,x):=by
    have E:(fun y=>F (y,x))=fun y=>‖f y • gamma n (x-y)‖:=by
      funext y
      by_cases hy:y∈ball (0:Euclidean n) 1
      · have hxy:x-y∈ball (0:Euclidean n) 2:=by
          have H:=norm_sub_le x y
          rw [mem_ball_zero_iff] at hx hy ⊢
          linarith
        change |f y| * K (x-y)=‖f y • gamma n (x-y)‖
        rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          show K (x-y)=|gamma n (x-y)| from indicator_of_mem hxy _]
      · change |f y| * K (x-y)=‖f y • gamma n (x-y)‖
        rw [hsupport y hy,abs_zero,zero_mul,zero_smul,norm_zero]
    rw [E,←Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  change (∫ x in U,|euclideanConvolution f (gamma n) x|)≤_
  calc
    _≤∫ x in U,∫ y,F (y,x):=setIntegral_mono_on hNI.abs hFiR.integrableOn measurableSet_ball hpt
    _≤∫ x,∫ y,F (y,x):=integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun x=>integral_nonneg fun y=>F0 (y,x)) hFiR
    _=∫ y,∫ x,F (y,x):=(integral_integral_swap hFi).symm
    _=_:=by
      have E:(fun y=>∫ x,F (y,x))=fun y=>C*|f y|:=by
        funext y
        dsimp [F]
        rw [integral_const_mul,hkE,mul_comm]
      rw [E,integral_const_mul]

/-- Harmonic gradient bound in a fixed ball, with the actual L¹ values
as input. This uses the derivative of the normalized smooth radial
mean kernel. -/
theorem harmonic_unit_quarter_gradient_bound (hn:0<n):
    ∃C≥0,∀h:Euclidean n→ℝ,ContDiff ℝ ∞ h→
      (∀x∈ball 0 (1/4),Δ h x=0)→
      ‖fderiv ℝ h 0‖≤C*(∫ x in ball (0:Euclidean n) (1/4),|h x|):=by
  let κ:=euclideanRadialKernel (n:=n) (1/16)
  have hk:ContDiff ℝ ∞ κ:=euclideanRadialKernel_smooth _
  have hkC:HasCompactSupport κ:=euclideanRadialKernel_compact (by norm_num)
  have hk1:ContDiff ℝ ∞ (fderiv ℝ κ):=hk.fderiv_right (by simp)
  obtain ⟨C,hC,hbd⟩:=compact_kernel_uniform_bound hk1.continuous (hkC.fderiv ℝ)
  refine ⟨C,hC,?_⟩
  intro h hh hLap
  let V:=ball (0:Euclidean n) (1/4)
  let h0:=V.indicator h
  have hi:IntegrableOn h V:=
    (hh.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h0I:Integrable h0:=(integrable_indicator_iff measurableSet_ball).mpr hi
  let g:=euclideanConvolution h0 κ
  have hg:ContDiff ℝ ∞ g:=euclideanConvolution_smooth h0I.locallyIntegrable hk hkC
  have hD:fderiv ℝ g=euclideanConvolution h0 (fderiv ℝ κ):=
    euclideanConvolution_fderiv h0I.locallyIntegrable hk hkC
  have he:EqOn g h (ball (0:Euclidean n) (1/8)):=by
    intro x hx
    have hsub:closedBall x (1/16)⊆V:=by
      intro y hy
      have H:=dist_triangle y x (0:Euclidean n)
      change dist y (0:Euclidean n)<1/4
      linarith [mem_closedBall.mp hy,mem_ball.mp hx]
    calc
      g x=euclideanConvolution h κ x:=by
        unfold g euclideanConvolution
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy:y∈V
        · rw [show h0 y=h y from indicator_of_mem hy _]
        · have H:x-y∉tsupport κ:=by
            intro hz
            have H0:=euclideanRadialKernel_support (n:=n) (show (0:ℝ)<1/16 by norm_num) hz
            apply hy
            apply hsub
            rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
            exact mem_closedBall_zero_iff.mp H0
          rw [image_eq_zero_of_notMem_tsupport H,smul_zero,smul_zero]
      _=h x:=by
        rw [euclideanConvolution_scalar_swap]
        have H:=euclideanRadialKernel_harmonic_mean_at hn (show (0:ℝ)<1/16 by norm_num) hh x
          (fun y hy=>hLap y (hsub (ball_subset_closedBall hy)))
        simpa only [euclideanConvolution,smul_eq_mul,mul_comm,κ] using H
  have hEqD:fderiv ℝ h 0=fderiv ℝ g 0:=by
    have H:g=ᶠ[𝓝 (0:Euclidean n)]h:=by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show (0:ℝ)<1/8 by norm_num))] with x hx
      exact he hx
    exact H.symm.fderiv_eq
  rw [hEqD,hD]
  have H:=bounded_kernel_convolution hk1.continuous (hkC.fderiv ℝ) hbd h0I 0
  have E:(∫ y,|h0 y|)=∫ y in V,|h y|:=zero_extension_abs_integral measurableSet_ball _
  rwa [E] at H

/-- Fixed unit-ball form of the actual center gradient estimate.
The source need only be smooth locally in its defining ball. -/
theorem euclidean_unit_gradient_estimate (hn:3≤n):
    ∃C≥0,∀u:Euclidean n→ℝ,ContDiff ℝ ∞ u→∀M≥0,
      (∀x∈ball 0 1,|u x|≤M)→
      ‖fderiv ℝ u 0‖≤C*(M+
        ∫ y in ball (0:Euclidean n) 1,‖y‖^((1:ℝ)-n)*|Δ u y|):=by
  have hn0:0<n:=by omega
  let : Nonempty (Fin n) := ⟨⟨0,hn0⟩⟩
  let : Nontrivial (Euclidean n) := inferInstance
  have hS:=euclideanSurfaceMass_pos hn0
  obtain ⟨G,hG,hGbd⟩:=gamma_unit_L1_bound hn
  obtain ⟨H,hH,hHbd⟩:=harmonic_unit_quarter_gradient_bound hn0
  let V:=ball (0:Euclidean n) (1/4)
  let W:=volume.real V
  let C:=max (H*W) ((euclideanSurfaceMass n)⁻¹+H*G)
  have hW:0≤W:=measureReal_nonneg
  refine ⟨C, (mul_nonneg hH hW).trans (le_max_left _ _),?_⟩
  intro u hu M hM huM
  let U:=ball (0:Euclidean n) 1
  let f:=U.indicator (Δ u)
  have hΔc:Continuous (Δ u):=(euclidean_laplacian_smooth hu).continuous
  have hUI:IntegrableOn u U:=
    (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hfI:Integrable f:=(integrable_indicator_iff measurableSet_ball).mpr
    ((hΔc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  let a:ℝ:=(n:ℝ)+1
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn0
  have ha:1<a:=by dsimp [a];linarith
  have hcon:a.HolderConjugate (Real.conjExponent a):=Real.HolderConjugate.conjExponent ha
  have hfLp:MemLp f (ENNReal.ofReal a) volume:=by
    rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
    obtain ⟨B,hB⟩:=(isCompact_closedBall (0:Euclidean n) 1).exists_bound_of_continuousOn hΔc.continuousOn
    let : IsFiniteMeasure (volume.restrict (ball (0:Euclidean n) 1)) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact measure_ball_lt_top⟩
    exact MemLp.of_bound hΔc.aestronglyMeasurable B (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hB x (ball_subset_closedBall hx))
  let N:=euclideanConvolution f (gamma n)
  have hN:=gamma_convolution_C1 hn (show (n:ℝ)<a by dsimp [a];linarith) hcon hfLp hfI
  have hNC:ContDiff ℝ 1 N:=hN.2.2.1
  have hND:fderiv ℝ N=euclideanConvolution f (fderiv ℝ (gamma n)):=hN.2.2.2
  let P:=∫ y in U,‖y‖^((1:ℝ)-n)*|Δ u y|
  have hPi:IntegrableOn (fun y=>‖y‖^((1:ℝ)-n)*|Δ u y|) U:=by
    obtain ⟨B,hB⟩:=(isCompact_closedBall (0:Euclidean n) 1).exists_bound_of_continuousOn hΔc.continuousOn
    apply ((truncatedPower_integrable (b:=(1:ℝ)-n) hn0 (by ring_nf;norm_num)
      (show (0:ℝ)<1 by norm_num)).const_mul (max B 0)).mono'
    · exact (((continuous_norm.measurable.pow_const _).mul hΔc.abs.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have Hx:|Δ u x|≤max B 0:=
        (by simpa only [Real.norm_eq_abs] using hB x (ball_subset_closedBall hx) : |Δ u x|≤B).trans (le_max_left _ _)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)),mul_comm]
      exact mul_le_mul_of_nonneg_right Hx (Real.rpow_nonneg (norm_nonneg _) _)
  have hP:0≤P:=setIntegral_nonneg measurableSet_ball fun _ _=>mul_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
  have hJ:(∫ y,|f y|)≤P:=by
    rw [zero_extension_abs_integral measurableSet_ball]
    have hI:IntegrableOn (fun y=>|Δ u y|) U:=((hΔc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Euclidean n) 1)).mono_set ball_subset_closedBall).abs
    apply setIntegral_mono_ae_restrict hI hPi
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae ((volume:Measure (Euclidean n)).ae_ne 0)] with y hy hy0
    have hy1:‖y‖≤1:=(mem_ball_zero_iff.mp hy).le
    have hn':(3:ℝ)≤n:=by exact_mod_cast hn
    have hp1:1≤‖y‖^((1:ℝ)-n):=by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy0) hy1 (by linarith : (1:ℝ)-n≤0)
    exact le_mul_of_one_le_left (abs_nonneg _) hp1
  have hDb:‖fderiv ℝ N 0‖≤(euclideanSurfaceMass n)⁻¹*P:=by
    rw [hND]
    unfold euclideanConvolution
    have H:=norm_integral_le_integral_norm (μ:=(volume:Measure (Euclidean n))) (fun y=>f y • fderiv ℝ (gamma n) (0-y))
    apply H.trans
    rw [show (fun y=>‖f y • fderiv ℝ (gamma n) (0-y)‖)=
      U.indicator (fun y=>‖Δ u y • fderiv ℝ (gamma n) (0-y)‖) by
        funext y;by_cases hy:y∈U <;> simp [f,hy,indicator]]
    rw [integral_indicator measurableSet_ball]
    have EQ:∀ᵐ y ∂volume.restrict U,‖Δ u y • fderiv ℝ (gamma n) (0-y)‖=
        (euclideanSurfaceMass n)⁻¹*(‖y‖^((1:ℝ)-n)*|Δ u y|):=by
      filter_upwards [ae_restrict_of_ae ((volume:Measure (Euclidean n)).ae_ne 0)] with y hy
      rw [norm_smul,gamma_fderiv_norm hn (by simpa using hy),zero_sub,norm_neg,Real.norm_eq_abs]
      ring
    rw [integral_congr_ae EQ,integral_const_mul]
  have hNI:IntegrableOn N U:=
    (hNC.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hVU:V⊆U:=ball_subset_ball (by norm_num)
  have hN1:(∫ x in V,|N x|)≤G*P:=
    (hGbd f hfI (fun x hx=>indicator_of_notMem hx _) hN.1 (hNI.mono_set hVU)).trans
      (mul_le_mul_of_nonneg_left hJ hG)
  let w:=fun x=>u x-N x
  have hwI:IntegrableOn w U:=hUI.sub hNI
  have hweak:∀φ,IsSmoothTestOn U φ→(∫x,w x*Δ φ x)=0:=by
    intro φ hφ
    have hInt:=local_test_mul_integrable measurableSet_ball hUI (euclidean_laplacian_test hφ)
    have hNw:=gamma_convolution_weak hn hfI φ hφ.1 hφ.2.1
    change Integrable (fun x=>N x*Δ φ x)∧(∫x,N x*Δ φ x)=∫x,f x*φ x at hNw
    simp only [w,sub_mul]
    rw [integral_sub hInt hNw.1,euclideanWeakSchauder_integral_green_second (hu.of_le (by simp))
      (hφ.1.of_le (by simp)) hφ.2.1,hNw.2,localized_test_integral hφ,sub_self]
  have hex:4*(1/4:ℝ)=1:=by norm_num
  obtain ⟨h0,hh0,hAE,hLap⟩:=weak_harmonic_local_smooth_representative hn0 (show (0:ℝ)<1/4 by norm_num)
    0 w (by rw [hex];exact hwI) (by rw [hex];exact hweak)
  have he:EqOn w h0 V:=Measure.eqOn_open_of_ae_eq hAE isOpen_ball
    (hu.continuous.sub hNC.continuous).continuousOn hh0.continuous.continuousOn
  have hD0:fderiv ℝ w 0=fderiv ℝ h0 0:=by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show (0:ℝ)<1/4 by norm_num))] with x hx
    exact he hx
  have hL1:(∫ x in V,|h0 x|)≤W*M+G*P:=by
    have E:(∫ x in V,|h0 x|)=∫ x in V,|w x|:=
      setIntegral_congr_fun measurableSet_ball fun x hx=>congrArg abs (he hx).symm
    have hconst:IntegrableOn (fun _:Euclidean n=>M) V:=integrableOn_const measure_ball_lt_top.ne
    rw [E]
    have H1:(∫ x in V,|w x|)≤∫ x in V,M+|N x|:=
      setIntegral_mono_on (hwI.mono_set hVU).abs (hconst.add (hNI.mono_set hVU).abs)
        measurableSet_ball fun x hx=>(abs_sub (u x) (N x)).trans
          (add_le_add (huM _ (hVU hx)) le_rfl)
    rw [integral_add hconst (hNI.mono_set hVU).abs,integral_const,smul_eq_mul] at H1
    have hreal:(volume.restrict V).real univ=W:=by simp [W,Measure.real]
    rw [hreal] at H1
    exact H1.trans (add_le_add le_rfl hN1)
  have hD1:‖fderiv ℝ w 0‖≤H*(W*M+G*P):=by
    rw [hD0]
    exact (hHbd h0 hh0 hLap).trans (mul_le_mul_of_nonneg_left hL1 hH)
  have hDu:fderiv ℝ u 0=fderiv ℝ w 0+fderiv ℝ N 0:=by
    unfold w
    rw [fderiv_fun_sub (hu.differentiable (by simp) _) (hNC.differentiable one_ne_zero _),sub_add_cancel]
  rw [hDu]
  calc
    _≤H*(W*M+G*P)+(euclideanSurfaceMass n)⁻¹*P:=(norm_add_le _ _).trans (add_le_add hD1 hDb)
    _=(H*W)*M+((euclideanSurfaceMass n)⁻¹+H*G)*P:=by ring
    _≤C*M+C*P:=add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hP)
    _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
