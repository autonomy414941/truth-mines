/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeProjectedPotentialMass
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialCutoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Hölder continuity of the actual fixed-ball Newton potentials

The near part uses the true power mass at the two centers. The far part
uses the derivative kernel along the straight segment. The integration
domain is fixed for both potential values, including the divergence
potential; there is no changing cut-off boundary term.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem far_difference_nat_power {n p:ℕ}{F:Type*}
    [NormedAddCommGroup F][NormedSpace ℝ F] {K:Euclidean n→F}{B:ℝ}(hB:0≤B)
    (hDiff:∀z≠0,DifferentiableAt ℝ K z)
    (hDer:∀z≠0,‖fderiv ℝ K z‖≤B*(‖z‖^p)⁻¹)
    {z w:Euclidean n}(hz:z≠0)(hfar:2*‖z-w‖≤‖z‖):
    ‖K z-K w‖≤B*2^p*‖z-w‖*(‖z‖^p)⁻¹:=by
  let δ:=‖z-w‖
  let D:=closedBall z δ
  have hzpos:0<‖z‖:=norm_pos_iff.mpr hz
  have h1:∀v∈D,‖z‖/2≤‖v‖:=by
    intro v hv
    have H:=norm_sub_norm_le z v
    rw [norm_sub_rev] at H
    rw [mem_closedBall,dist_eq_norm] at hv
    dsimp [δ] at hv
    linarith
  have h2:∀v∈D,v≠0:=by
    intro v hv H
    have J:=h1 v hv
    rw [H,norm_zero] at J
    linarith
  have hbd:∀v∈D,‖fderiv ℝ K v‖≤B*((‖z‖/2)^p)⁻¹:=by
    intro v hv
    apply (hDer v (h2 v hv)).trans
    gcongr
    exact h1 v hv
  have hw:w∈D:=by rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
  have H:‖K w-K z‖≤B*((‖z‖/2)^p)⁻¹*‖w-z‖:=
    (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv=>hDiff v (h2 v hv)) hbd (mem_closedBall_self (norm_nonneg _)) hw
  rw [norm_sub_rev (K w) (K z),norm_sub_rev w z,div_pow,inv_div] at H
  exact H.trans_eq (by simp only [div_eq_mul_inv];ring)

/-- Abstract integration step, corresponding to the actual fixed ball in
the Newton representation. Both ordinary integrability and the uniform
value/Hölder bounds follow from the near and far mass estimates. -/
theorem fixedBall_potential_holder_of_power_mass {n p:ℕ}(hn:0<n)
    {α A B D R:ℝ}(hα:0<α)(_hA:0≤A)(hB:0≤B)(hD:0≤D)(hR:0<R)
    (c:Euclidean n)(g:Euclidean n→ℝ)(hg0:∀y,0≤g y)
    (hMass:ProjectedPowerMass (volume.restrict (ball c R)) g p α A)
    (K:Euclidean n→Euclidean n→ℝ)(hKm:∀x,Measurable (K x))
    (hSize:∀x y,x≠y→|K x y|≤B*((‖x-y‖^p)⁻¹*g y))
    (hFar:∀x x' y,x≠y→2*‖x-x'‖≤‖x-y‖→
      |K x y-K x' y|≤(D*‖x-x'‖)*((‖x-y‖^(p+1))⁻¹*g y)):
    let N:=fun x=>∫ y in ball c R,K x y
    (∀x∈ball c (R/2),IntegrableOn (K x) (ball c R) ∧ |N x|≤B*A*(2*R)^α) ∧
    ∀x∈ball c (R/2),∀x'∈ball c (R/2),
      |N x-N x'|≤A*(B*(2^α+3^α)+D*2^(α-1))*‖x-x'‖^α:=by
  let :Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let :Nontrivial (Euclidean n):=inferInstance
  let ν:=volume.restrict (ball c R)
  let N:=fun x=>∫ y,K x y ∂ν
  let P:=fun x y:Euclidean n=>(‖x-y‖^p)⁻¹*g y
  let Q:=fun x y:Euclidean n=>(‖x-y‖^(p+1))⁻¹*g y
  have hP(x y:Euclidean n):0≤P x y:=mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) (hg0 y)
  have hQ(x y:Euclidean n):0≤Q x y:=mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) (hg0 y)
  have hne(x:Euclidean n):∀ᵐ y ∂ν,x≠y:=by
    filter_upwards [((volume:Measure (Euclidean n)).ae_ne x).filter_mono (ae_mono Measure.restrict_le_self)] with y hy
    exact hy.symm
  have hI(x:Euclidean n)(hx:x∈ball c (R/2)):Integrable (K x) ν ∧ |N x|≤B*A*(2*R)^α:=by
    have hs:ball c R⊆ball x (2*R):=by
      intro y hy
      have H:=dist_triangle y c x
      rw [dist_comm c x] at H
      exact mem_ball.mpr (H.trans_lt (by linarith [mem_ball.mp hy,mem_ball.mp hx]))
    have hν:ν.restrict (ball x (2*R))=ν:=by
      unfold ν;rw [Measure.restrict_restrict measurableSet_ball,inter_eq_right.mpr hs]
    obtain ⟨hi,hb⟩:=hMass.1 x (2*R) (by positivity)
    change Integrable (P x) (ν.restrict (ball x (2*R))) at hi
    change (∫ y,P x y ∂ν.restrict (ball x (2*R)))≤_ at hb
    rw [hν] at hi hb
    have hKi:Integrable (K x) ν:=by
      apply (hi.const_mul B).mono' (hKm x).aestronglyMeasurable
      filter_upwards [hne x] with y hy
      simpa only [Real.norm_eq_abs,P] using hSize x y hy
    refine ⟨hKi,?_⟩
    calc
      |N x|≤∫ y,|K x y| ∂ν:=by simpa only [N,Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ν) (K x)
      _≤∫ y,B*P x y ∂ν:=by
        apply integral_mono_ae hKi.abs (hi.const_mul B)
        filter_upwards [hne x] with y hy
        exact hSize x y hy
      _=B*(∫ y,P x y ∂ν):=integral_const_mul B _
      _≤B*(A*(2*R)^α):=mul_le_mul_of_nonneg_left hb hB
      _=_:=by ring
  change (∀x∈ball c (R/2),Integrable (K x) ν ∧ |N x|≤_)∧_
  refine ⟨hI,?_⟩
  intro x hx x' hx'
  by_cases h:x=x'
  · subst x'
    rw [sub_self,abs_zero,sub_self,norm_zero,Real.zero_rpow hα.ne',mul_zero]
  let δ:=‖x-x'‖
  have hδ:0<δ:=norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let U:=ball x (2*δ)
  have hU:MeasurableSet U:=measurableSet_ball
  have hUF:Uᶜ={y:Euclidean n|2*δ≤‖x-y‖}:=by ext y;simp [U,mem_ball,dist_eq_norm,norm_sub_rev]
  have hsub:U⊆ball x' (3*δ):=by
    intro y hy
    have hT:=dist_triangle y x x'
    have hd:dist x x'=δ:=dist_eq_norm _ _
    exact mem_ball.mpr (hT.trans_lt (by linarith [mem_ball.mp hy]))
  obtain ⟨hP1,hB1⟩:=hMass.1 x (2*δ) (by positivity)
  obtain ⟨hP2,hB2⟩:=hMass.1 x' (3*δ) (by positivity)
  obtain ⟨hQ1,hB3⟩:=hMass.2 x (2*δ) (by positivity)
  have hP2':IntegrableOn (P x') U ν:=hP2.mono_set hsub
  have hB2':(∫ y in U,P x' y ∂ν)≤A*(3*δ)^α:=
    (setIntegral_mono_set hP2 (Eventually.of_forall (hP x')) hsub.eventuallyLE).trans hB2
  let L:=fun y=>|K x y-K x' y|
  have hLi:Integrable L ν:=((hI x hx).1.sub (hI x' hx').1).abs
  have hNear:(∫ y in U,L y ∂ν)≤B*(A*(2*δ)^α + A*(3*δ)^α):=by
    calc
      _≤∫ y in U,B*(P x y+P x' y) ∂ν:=by
        apply integral_mono_ae hLi.integrableOn ((hP1.add hP2').const_mul B)
        filter_upwards [(hne x).filter_mono (ae_mono Measure.restrict_le_self),
          (hne x').filter_mono (ae_mono Measure.restrict_le_self)] with y hy hy'
        calc
          L y≤|K x y|+|K x' y|:=abs_sub _ _
          _≤B*P x y+B*P x' y:=add_le_add (hSize x y hy) (hSize x' y hy')
          _=_:=by simp only [P,Pi.add_apply];ring
      _=B*((∫ y in U,P x y ∂ν)+∫ y in U,P x' y ∂ν):=by
        rw [integral_const_mul,integral_add hP1 hP2']
      _≤_:=mul_le_mul_of_nonneg_left (add_le_add hB1 hB2') hB
  have hFarMass:(∫ y in Uᶜ,L y ∂ν)≤D*δ*(A*(2*δ)^(α-1)):=by
    rw [hUF]
    calc
      _≤∫ y in {y|2*δ≤‖x-y‖},(D*δ)*Q x y ∂ν:=by
        apply integral_mono_ae hLi.integrableOn (hQ1.const_mul (D*δ))
        filter_upwards [(hne x).filter_mono (ae_mono Measure.restrict_le_self),
          ae_restrict_mem (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)] with y hy hfar
        exact hFar x x' y hy hfar
      _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hB3 (by positivity)
  calc
    |N x-N x'|=|∫ y,K x y-K x' y ∂ν|:=by rw [integral_sub (hI x hx).1 (hI x' hx').1]
    _≤∫ y,L y ∂ν:=by simpa only [Real.norm_eq_abs,L] using norm_integral_le_integral_norm (μ:=ν) (fun y=>K x y-K x' y)
    _=(∫ y in U,L y ∂ν)+∫ y in Uᶜ,L y ∂ν:=(integral_add_compl hU hLi).symm
    _≤B*(A*(2*δ)^α+A*(3*δ)^α)+D*δ*(A*(2*δ)^(α-1)):=add_le_add hNear hFarMass
    _=_:=by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hδ.le,Real.mul_rpow (by norm_num : (0:ℝ)≤3) hδ.le,
        Real.mul_rpow (by norm_num : (0:ℝ)≤2) hδ.le]
      have E:δ*δ^(α-1)=δ^α:=by
        calc
          _=δ^(1:ℝ)*δ^(α-1):=by rw [Real.rpow_one]
          _=δ^(1+(α-1)):=by rw [Real.rpow_add hδ]
          _=δ^α:=by congr 1;ring
      change B*(A*(2^α*δ^α)+A*(3^α*δ^α))+D*δ*(A*(2^(α-1)*δ^(α-1)))=_
      calc
        _=B*(A*(2^α*δ^α)+A*(3^α*δ^α))+D*A*2^(α-1)*(δ*δ^(α-1)):=by ring
        _=_:=by rw [E];ring

private theorem inv_nat_kernel_rpow (x:ℝ)(hx:0≤x)(p:ℕ):
    x^(-(p:ℝ))=(x^p)⁻¹:=by rw [Real.rpow_neg hx,Real.rpow_natCast]

/-- The actual scalar Newton potential. The dimension is p+2, so the
kernel is precisely the inverse p-th power. -/
theorem fixedBall_newton_value_holder {p:ℕ}(hp:0<p)
    {α A R:ℝ}(hα:0<α)(hA:0≤A)(hR:0<R):
    ∃W≥0,∃H≥0,∀(c:Euclidean (p+2))(g:Euclidean (p+2)→ℝ),Measurable g→
      ProjectedPowerMass (volume.restrict (ball c R)) (fun y=>|g y|) p α A→
      let N:=fun x=>∫ y in ball c R,gamma (p+2) (x-y)*g y
      (∀x∈ball c (R/2),IntegrableOn (fun y=>gamma (p+2) (x-y)*g y) (ball c R)∧|N x|≤W)∧
      ∀x∈ball c (R/2),∀x'∈ball c (R/2),|N x-N x'|≤H*‖x-x'‖^α:=by
  let n:=p+2
  let B:=valueConstant n
  let D:ℝ:=(euclideanSurfaceMass n)⁻¹
  have hD:0≤D:=inv_nonneg.mpr (euclideanSurfaceMass_pos (n:=n) (by omega)).le
  have hB:0≤B:=abs_nonneg _
  have hn:3≤n:=by omega
  have hpow (z:Euclidean n):‖z‖^((2:ℝ)-n)=(‖z‖^p)⁻¹:=by
    rw [show (2:ℝ)-n=-(p:ℝ) by dsimp[n];push_cast;ring,inv_nat_kernel_rpow _ (norm_nonneg _)]
  have hp1 (z:Euclidean n):‖z‖^((1:ℝ)-n)=(‖z‖^(p+1))⁻¹:=by
    rw [show (1:ℝ)-n=-((p+1:ℕ):ℝ) by dsimp[n];push_cast;ring,inv_nat_kernel_rpow _ (norm_nonneg _)]
  refine ⟨B*A*(2*R)^α,by positivity,A*(B*(2^α+3^α)+(D*2^(p+1))*2^(α-1)),by positivity,?_⟩
  intro c g hg hMass
  have H:=fixedBall_potential_holder_of_power_mass (n:=n) (p:=p) (by omega) hα hA hB
    (show 0≤D*2^(p+1) by positivity) hR c (fun y=>|g y|) (fun _=>abs_nonneg _) hMass
    (fun x y=>gamma n (x-y)*g y)
    (fun x=>(show Measurable (gamma n) by unfold gamma;fun_prop).comp (measurable_const.sub measurable_id) |>.mul hg)
    (fun x y _=>by rw [abs_mul,gamma_abs,hpow];unfold B;ring_nf;exact le_rfl)
    (fun x x' y hy hfar=>by
      have H:=far_difference_nat_power (p:=p+1) hD
        (fun z hz=>(gamma_smoothAt hz).differentiableAt (by simp))
        (fun z hz=>by rw [gamma_fderiv_norm hn hz,hp1,div_eq_mul_inv];unfold D;rw [mul_comm])
        (sub_ne_zero.mpr hy) (w:=x'-y)
        (by simpa only [sub_sub_sub_cancel_right] using hfar)
      rw [sub_sub_sub_cancel_right,Real.norm_eq_abs] at H
      rw [←sub_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_right H (abs_nonneg _)).trans_eq (by ring))
  exact H

/-- The actual gradient-kernel potential of the vector source in
divergence form, with the same fixed integration domain. -/
theorem fixedBall_newton_divergence_holder {p:ℕ}(hp:0<p)
    {α A R:ℝ}(hα:0<α)(hA:0≤A)(hR:0<R):
    ∃W≥0,∃H≥0,∀(c:Euclidean (p+2))(F:Euclidean (p+2)→Euclidean (p+2)),Measurable F→
      ProjectedPowerMass (volume.restrict (ball c R)) (fun y=>‖F y‖) (p+1) α A→
      let N:=fun x=>∫ y in ball c R,fderiv ℝ (gamma (p+2)) (x-y) (F y)
      (∀x∈ball c (R/2),IntegrableOn (fun y=>fderiv ℝ (gamma (p+2)) (x-y) (F y)) (ball c R)∧|N x|≤W)∧
      ∀x∈ball c (R/2),∀x'∈ball c (R/2),|N x-N x'|≤H*‖x-x'‖^α:=by
  let n:=p+2
  let B:ℝ:=(euclideanSurfaceMass n)⁻¹
  let D:ℝ:=((n:ℝ)+1)/euclideanSurfaceMass n
  have hn:3≤n:=by omega
  have hm:=euclideanSurfaceMass_pos (n:=n) (by omega)
  have hB:0≤B:=by unfold B;positivity
  have hD:0≤D:=by unfold D;positivity
  have hp1 (z:Euclidean n):‖z‖^((1:ℝ)-n)=(‖z‖^(p+1))⁻¹:=by
    rw [show (1:ℝ)-n=-((p+1:ℕ):ℝ) by dsimp[n];push_cast;ring,inv_nat_kernel_rpow _ (norm_nonneg _)]
  refine ⟨B*A*(2*R)^α,by positivity,A*(B*(2^α+3^α)+(D*2^(p+1+1))*2^(α-1)),by positivity,?_⟩
  intro c F hF hMass
  have H:=fixedBall_potential_holder_of_power_mass (n:=n) (p:=p+1) (by omega) hα hA hB
    (show 0≤D*2^(p+1+1) by positivity) hR c (fun y=>‖F y‖) (fun _=>norm_nonneg _) hMass
    (fun x y=>fderiv ℝ (gamma n) (x-y) (F y))
    (fun x=>by
      have hm:Measurable (fun y=>fderiv ℝ (gamma n) (x-y)):=(measurable_fderiv ℝ (gamma n)).comp (measurable_const.sub measurable_id)
      have he:Continuous (fun v:(Euclidean n→L[ℝ]ℝ)×Euclidean n=>v.1 v.2):=continuous_fst.clm_apply continuous_snd
      exact he.measurable.comp (hm.prodMk hF))
    (fun x y hxy=>by
      have H:‖fderiv ℝ (gamma n) (x-y) (F y)‖≤‖fderiv ℝ (gamma n) (x-y)‖*‖F y‖:=
        ContinuousLinearMap.le_opNorm _ _
      rw [Real.norm_eq_abs,gamma_fderiv_norm hn (sub_ne_zero.mpr hxy),hp1,div_eq_mul_inv] at H
      exact H.trans_eq (by unfold B;ring))
    (fun x x' y hy hfar=>by
      have H:=far_difference_nat_power (p:=p+1+1) hD
        (fun z hz=>((gamma_smoothAt hz).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero)
        (fun z hz=>by
          apply (gamma_hessian_norm_le hn hz).trans_eq
          rw [show -(n:ℝ)=-((p+1+1:ℕ):ℝ) by dsimp[n],
            inv_nat_kernel_rpow _ (norm_nonneg _)]
          unfold D;ring)
        (sub_ne_zero.mpr hy) (w:=x'-y)
        (by simpa only [sub_sub_sub_cancel_right] using hfar)
      rw [sub_sub_sub_cancel_right] at H
      change |(fderiv ℝ (gamma n) (x-y)-fderiv ℝ (gamma n) (x'-y)) (F y)|≤_
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right H (norm_nonneg _))).trans_eq (by ring))
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
