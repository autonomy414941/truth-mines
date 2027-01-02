/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatNewtonMajorants
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftGradientGeometry
import Mathlib.Tactic

/-! # Actual local projected Newton value and gradient bounds

The finite cutoff source is supported in the outer radius-two ball;
at points of the unit ball its Newton kernels are the genuine
radius-three truncated kernels. The coarea bounds are the already
proved ones, and the planar case uses the literal planar kernels.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem compact_source_kernel_comparison {n:ℕ}{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (hn:0<n){projection:Euclidean n→Euclidean 2}(hproj:Measurable projection)
    {V:Euclidean 2→ℝ}(hV:Measurable V)(_hV0:∀x,0≤V x)
    {f:Euclidean n→ℝ}{g:Euclidean n→F}{K:Euclidean n→ℝ}
    (hKm:Measurable K)(_hK0:∀x,0≤K x){A:ℝ}(hA:0≤A)
    (hK:∀z, z≠0→‖z‖<3→‖g z‖≤A*K z)
    (c x:Euclidean n)(hx:x∈ball c 1)
    (hf:∀y∉ball c 2,f y=0)(hfv:∀y,|f y|≤V (projection y))
    (hI:Integrable (fun y=>f y • g (x-y))):
    ENNReal.ofReal ‖euclideanConvolution f g x‖≤
      ENNReal.ofReal A*(∫⁻ y in ball x 3,ENNReal.ofReal (K (x-y))*ENNReal.ofReal (V (projection y))):=by
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm (fun y=>f y • g (x-y)))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Eventually.of_forall (fun _=>norm_nonneg _)),
    ←lintegral_indicator measurableSet_ball]
  have hm:Measurable ((ball x 3).indicator
    (fun y=>ENNReal.ofReal (K (x-y))*ENNReal.ofReal (V (projection y)))):=
    (((hKm.comp (measurable_const.sub measurable_id)).ennreal_ofReal).mul
      (hV.comp hproj).ennreal_ofReal).indicator measurableSet_ball
  rw [←lintegral_const_mul _ hm]
  let : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let : Nontrivial (Euclidean n):=inferInstance
  apply lintegral_mono_ae
  filter_upwards [(volume:Measure (Euclidean n)).ae_ne x] with y hy
  by_cases hyB:y∈ball x 3
  · rw [indicator_of_mem hyB,norm_smul,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    have H:‖x-y‖<3:=by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hyB
    have H1:=hK (x-y) (sub_ne_zero.mpr (Ne.symm hy)) H
    rw [←mul_assoc,←ENNReal.ofReal_mul hA]
    calc
      _≤ENNReal.ofReal (V (projection y))*ENNReal.ofReal (A*K (x-y)):=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hfv y)) (ENNReal.ofReal_le_ofReal H1)
      _=_:=mul_comm _ _
  · have hyc:y∉ball c 2:=by
      intro H
      exact hyB (mem_ball.mpr (by linarith [mem_ball.mp H,mem_ball.mp hx,dist_triangle y c x,dist_comm c x]))
    rw [indicator_of_notMem hyB,hf y hyc,zero_smul,norm_zero,ENNReal.ofReal_zero,mul_zero]

theorem projected_smooth_newton_bounds {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection){C:ℝ}(_hC:0≤C)
    (hker:HasFlatLiftKernelBounds projection p C)
    (V:Euclidean 2→ℝ)(hV:Measurable V)(hV0:∀x,0≤V x)
    (c:Euclidean (p+2))(f:Euclidean (p+2)→ℝ)(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)
    (hSupp:∀y∉ball c 2,f y=0)(hfv:∀y,|f y|≤V (projection y)):
    let u:=euclideanConvolution f (gamma (p+2))
    ContDiff ℝ ∞ u ∧ (∀x,Δ u x=f x) ∧
      (∀x∈ball c 1,ENNReal.ofReal |u x|≤ENNReal.ofReal (valueConstant (p+2)*C)*
        flatNewtonLogConvolution 3 V (projection x)) ∧
      (∀x∈ball c 1,ENNReal.ofReal ‖fderiv ℝ u x‖≤
        ENNReal.ofReal ((euclideanSurfaceMass (p+2))⁻¹*C)*
          flatNewtonInverseConvolution 3 V (projection x)):=by
  let u:=euclideanConvolution f (gamma (p+2))
  have hn:3≤p+2:=by omega
  have H:=smooth_compact_newton_potential hn f hf hc
  have hS:0<euclideanSurfaceMass (p+2):=euclideanSurfaceMass_pos (by omega)
  have hA:0≤valueConstant (p+2):=abs_nonneg _
  let K0:=fun z:Euclidean (p+2)=>(‖z‖^p)⁻¹
  let K1:=fun z:Euclidean (p+2)=>(‖z‖^(p+1))⁻¹
  have hK0:∀z,0≤K0 z:=fun z=>by dsimp[K0];positivity
  have hK1:∀z,0≤K1 z:=fun z=>by dsimp[K1];positivity
  have hm0:Measurable K0:=(continuous_norm.measurable.pow_const _).inv
  have hm1:Measurable K1:=(continuous_norm.measurable.pow_const _).inv
  have hVal:∀z:Euclidean (p+2),z≠0→‖z‖<3→‖gamma (p+2) z‖≤valueConstant (p+2)*K0 z:=by
    intro z hz _
    rw [Real.norm_eq_abs,gamma_abs,show (2:ℝ)-(p+2:ℕ)=-(p:ℝ) by push_cast;ring,
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  have hV1:∀z:Euclidean (p+2),z≠0→‖z‖<3→
    ‖fderiv ℝ (gamma (p+2)) z‖≤(euclideanSurfaceMass (p+2))⁻¹*K1 z:=by
    intro z hz _
    rw [gamma_fderiv_norm hn hz,show (1:ℝ)-(p+2:ℕ)=-((p+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,div_eq_mul_inv]
    exact (mul_comm _ _).le
  refine ⟨H.1,H.2.1,?_,?_⟩
  · intro x hx
    have H0:=compact_source_kernel_comparison (by omega) hproj hV hV0 hm0 hK0 hA hVal c x hx hSupp hfv (H.2.2.2.1 x)
    have H1:=(hker x 3 (fun y=>ENNReal.ofReal (V y)) hV.ennreal_ofReal).1
    change ENNReal.ofReal ‖u x‖≤_ at H0
    rw [Real.norm_eq_abs] at H0
    refine H0.trans ?_
    rw [ENNReal.ofReal_mul hA,mul_assoc]
    exact mul_le_mul_of_nonneg_left H1 bot_le
  · intro x hx
    have H0:=compact_source_kernel_comparison (by omega) hproj hV hV0 hm1 hK1 (inv_nonneg.mpr hS.le)
      hV1 c x hx hSupp hfv (H.2.2.2.2 x)
    have H1:=(hker x 3 (fun y=>ENNReal.ofReal (V y)) hV.ennreal_ofReal).2
    rw [H.2.2.1]
    refine H0.trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hS.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left H1 bot_le

theorem planar_projected_smooth_newton_bounds
    (V:Plane→ℝ)(hV:Measurable V)(hV0:∀x,0≤V x)
    (c:Plane)(f:Plane→ℝ)(hf:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)
    (hSupp:∀y∉ball c 2,f y=0)(hfv:∀y,|f y|≤V y):
    let u:=euclideanConvolution f (planarGamma 3)
    ContDiff ℝ ∞ u ∧ (∀x,Δ u x=f x) ∧
      (∀x∈ball c 1,ENNReal.ofReal |u x|≤ENNReal.ofReal surfaceMass⁻¹*
        flatNewtonLogConvolution 3 V x) ∧
      (∀x∈ball c 1,∀i:Fin 2,ENNReal.ofReal |partialDeriv i u x|≤
        ENNReal.ofReal surfaceMass⁻¹*flatNewtonInverseConvolution 3 V x):=by
  have H:=planar_smooth_compact_newton_potential (R:=3) (by norm_num) f hf hc
  refine ⟨H.1,H.2.1,?_,?_⟩
  · intro x hx
    let K:=flatLogKernel 3
    have hval(z:Plane)(hz:z≠0)(hzR:‖z‖<3):‖planarGamma 3 z‖≤surfaceMass⁻¹*K z:=by
      have hnorm:0<‖z‖:=norm_pos_iff.mpr hz
      have hL:0≤diskLog 3 z:=diskLog_nonneg (by norm_num) (mem_ball_zero_iff.mpr hzR)
      rw [Real.norm_eq_abs,planarGamma,abs_div,abs_neg,abs_of_nonneg hL,abs_of_pos surfaceMass_pos]
      unfold K flatLogKernel
      rw [indicator_of_mem (show ‖z‖∈Ioo 0 3 from ⟨hnorm,hzR⟩),←show diskLog 3 z=Real.log (3/‖z‖) from rfl]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr surfaceMass_pos.le)
    have H0:=compact_source_kernel_comparison (by decide) (projection:=id) measurable_id hV hV0
      (flatLogKernel_measurable 3) (flatLogKernel_nonneg 3) (inv_nonneg.mpr surfaceMass_pos.le)
      hval c x hx hSupp hfv (by simpa [smul_eq_mul] using H.2.2.2.1 x)
    rw [Real.norm_eq_abs] at H0
    refine H0.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ bot_le
    unfold flatNewtonLogConvolution positiveEuclideanConvolution
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_mono
    intro y
    by_cases hy:y∈ball x 3
    · rw [indicator_of_mem hy]
      exact mul_comm _ _ |>.le
    · rw [indicator_of_notMem hy];exact bot_le
  · intro x hx i
    let K:=fun z:Plane=>‖z‖⁻¹
    have hval(z:Plane)(_hz:z≠0)(_hzR:‖z‖<3):‖planarGammaPartial i z‖≤surfaceMass⁻¹*K z:=by
      rw [Real.norm_eq_abs]
      exact planarGammaPartial_abs_le i z
    have H0:=compact_source_kernel_comparison (by decide) (projection:=id) measurable_id hV hV0
      (continuous_norm.measurable.inv) (fun z=>inv_nonneg.mpr (norm_nonneg z))
      (inv_nonneg.mpr surfaceMass_pos.le) hval c x hx hSupp hfv
      (by simpa [smul_eq_mul] using H.2.2.2.2 i x)
    rw [Real.norm_eq_abs] at H0
    rw [H.2.2.1 i]
    refine H0.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ bot_le
    simpa [flatNewtonInverseConvolution,inverseGradientKernel] using (planar_inverse_kernel_projection x 3
      (fun y=>ENNReal.ofReal (V y))).le

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
