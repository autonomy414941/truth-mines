/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHalfSpaceNewtonCancellation
import Mathlib.Tactic

/-! # Actual third Newton derivative and uniform second cutoff derivative

The Euclidean Newton kernel in dimension at least three has the
explicit differentiated radial Hessian and the order -(n+1)
third derivative bound. The smooth puncture cutoff is exactly
homogeneous under simultaneous rescaling of its argument and
radius; its second derivative has the order -n bound uniformly
in that cutoff radius. These are the kernel estimates needed in
the classical near/far Hessian proof of Lecture 10. No full
one-sided regularity result is asserted here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff BigOperators RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

-- Standard Mathlib operator norm instances, registered as local
-- elaboration shortcuts for nested continuous linear maps.
local instance newtonFirstNorm (n:ℕ):NormedAddCommGroup (E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedAddCommGroup
local instance newtonFirstSpace (n:ℕ):NormedSpace ℝ (E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedSpace
local instance newtonSecondNorm (n:ℕ):NormedAddCommGroup (E n→L[ℝ]E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedAddCommGroup
local instance newtonSecondSpace (n:ℕ):NormedSpace ℝ (E n→L[ℝ]E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedSpace
local instance newtonThirdNorm (n:ℕ):NormedAddCommGroup (E n→L[ℝ]E n→L[ℝ]E n→L[ℝ]ℝ):=
  ContinuousLinearMap.toNormedAddCommGroup

private theorem fderiv_apply_fixed {n:ℕ}{F:E n→E n→L[ℝ]ℝ}{x:E n}
    (hF:DifferentiableAt ℝ F x)(u w:E n):
    fderiv ℝ (fun y=>F y u) x w=fderiv ℝ F x w u:=by
  rw [fderiv_clm_apply hF (differentiableAt_const u)]
  simp [ContinuousLinearMap.flip_apply]

private theorem gamma_hessian_scalar_derivative {n:ℕ}{x:E n}(hx:x≠0)(u v w:E n):
    fderiv ℝ (fun y=>fderiv ℝ (fderiv ℝ (gamma n)) y u v) x w=
      fderiv ℝ (fderiv ℝ (fderiv ℝ (gamma n))) x w u v:=by
  have hh:ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (gamma n))) x:=
    ((gamma_smoothAt hx).fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  have hu:DifferentiableAt ℝ (fun y=>fderiv ℝ (fderiv ℝ (gamma n)) y u) x:=
    (hh.clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [fderiv_apply_fixed hu]
  rw [fderiv_clm_apply (hh.differentiableAt (by simp)) (differentiableAt_const u)]
  simp [ContinuousLinearMap.flip_apply]

/-- The genuine third derivative of the signed Newton fundamental
kernel, obtained by differentiating its radial bilinear Hessian. -/
theorem gamma_third_apply {n:ℕ}(hn:3≤n){x:E n}(hx:x≠0)(w u v:E n):
    fderiv ℝ (fderiv ℝ (fderiv ℝ (gamma n))) x w u v=
      (-(n:ℝ)*radialWeight n x/‖x‖^2)*
      ((inner ℝ x w)*(inner ℝ u v)+(inner ℝ w u)*(inner ℝ x v)+
        (inner ℝ x u)*(inner ℝ w v)-((n:ℝ)+2)/‖x‖^2*
          (inner ℝ x w)*(inner ℝ x u)*(inner ℝ x v)):=by
  have hr:‖x‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hEq:(fun y=>fderiv ℝ (fderiv ℝ (gamma n)) y u v)=ᶠ[𝓝 x]
      fun y=>radialWeight n y*((inner ℝ u v)-(n:ℝ)/‖y‖^2*(inner ℝ y u)*(inner ℝ y v)):=by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x∈({0}:Set (E n))ᶜ from hx)] with y hy
    exact gamma_hessian_apply hn hy u v
  have hw0:DifferentiableAt ℝ (radialWeight n) x:=by
    unfold radialWeight
    exact (differentiableAt_const _).mul
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt.rpow_const (Or.inl hr))
  have hw:HasFDerivAt (radialWeight n)
      ((-(n:ℝ)*radialWeight n x/‖x‖^2) • innerSL ℝ x) x:=by
    rw [←radialWeight_fderiv (by omega:0<n) hx]
    exact hw0.hasFDerivAt
  have hcoef0:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
      (p:=(-1:ℝ)) (Or.inl hr)).const_mul (n:ℝ)
  have hcoef:HasFDerivAt (fun y:E n=>(n:ℝ)/‖y‖^2)
      ((-2*(n:ℝ)/(‖x‖^2)^2) • innerSL ℝ x) x:=by
    convert hcoef0 using 1
    · funext y
      rw [Real.rpow_neg_one]
      ring
    · ext z
      simp only [smul_apply,smul_eq_mul]
      rw [show (-1:ℝ)-1= -2 by norm_num,Real.rpow_neg (sq_nonneg ‖x‖),
        show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp
      ring
  have hU:HasFDerivAt (fun y:E n=>inner ℝ y u) (innerSL ℝ u) x:=by
    convert (innerSL ℝ u).hasFDerivAt (x:=x) using 1
    funext y
    exact real_inner_comm _ _
  have hV:HasFDerivAt (fun y:E n=>inner ℝ y v) (innerSL ℝ v) x:=by
    convert (innerSL ℝ v).hasFDerivAt (x:=x) using 1
    funext y
    exact real_inner_comm _ _
  have hF:=hw.mul ((hasFDerivAt_const (c:=inner ℝ u v) x).sub ((hcoef.mul hU).mul hV))
  have HF:=hF.fderiv
  change fderiv ℝ (fun y=>radialWeight n y*((inner ℝ u v)-(n:ℝ)/‖y‖^2*(inner ℝ y u)*(inner ℝ y v))) x=_ at HF
  rw [←gamma_hessian_scalar_derivative hx u v w,hEq.fderiv_eq,HF]
  simp only [add_apply,sub_apply,smul_apply,zero_apply,smul_eq_mul,ContinuousLinearMap.neg_apply,
    innerSL_apply_apply,real_inner_comm u w,real_inner_comm v w,Pi.mul_apply,Pi.sub_apply]
  field_simp
  ring

/-- Off the actual origin the third derivative is of order
-(n+1), in the true iterated operator norm. -/
theorem gamma_third_norm_le {n:ℕ}(hn:3≤n){x:E n}(hx:x≠0):
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gamma n))) x‖≤
      ((n:ℝ)*((n:ℝ)+5))*‖x‖^(-(n:ℝ)-1)/euclideanSurfaceMass n:=by
  have hr:0<‖x‖:=norm_pos_iff.mpr hx
  have hw:=radialWeight_nonneg (by omega:0<n) x
  have hN:0≤(n:ℝ):=Nat.cast_nonneg _
  let C:ℝ:=(n:ℝ)*((n:ℝ)+5)*radialWeight n x/‖x‖
  have hC:0≤C:=by positivity
  have hCoeff:0≤((n:ℝ)+2)/‖x‖^2:=by positivity
  have hbound(w u v:E n):
      |fderiv ℝ (fderiv ℝ (fderiv ℝ (gamma n))) x w u v|≤C*‖w‖*‖u‖*‖v‖:=by
    rw [gamma_third_apply hn hx,abs_mul,abs_div,abs_mul,abs_neg,abs_of_nonneg hN,
      abs_of_nonneg hw,abs_of_nonneg (sq_nonneg ‖x‖)]
    let A:=inner ℝ x w*inner ℝ u v
    let B:=inner ℝ w u*inner ℝ x v
    let D:=inner ℝ x u*inner ℝ w v
    let Q:=((n:ℝ)+2)/‖x‖^2*inner ℝ x w*inner ℝ x u*inner ℝ x v
    have hsum:|A+B+D-Q|≤|A|+|B|+|D|+|Q|:=by
      calc
        _≤|A+B+D|+|Q|:=abs_sub _ _
        _≤(|A+B|+|D|)+|Q|:=by gcongr;exact abs_add_le _ _
        _≤_:=by gcongr;exact abs_add_le _ _
    calc
      _≤((n:ℝ)*radialWeight n x/‖x‖^2)*(|A|+|B|+|D|+|Q|):=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _≤((n:ℝ)*radialWeight n x/‖x‖^2)*
        ((‖x‖*‖w‖)*(‖u‖*‖v‖)+(‖w‖*‖u‖)*(‖x‖*‖v‖)+
          (‖x‖*‖u‖)*(‖w‖*‖v‖)+((n:ℝ)+2)/‖x‖^2*(‖x‖*‖w‖)*(‖x‖*‖u‖)*(‖x‖*‖v‖)):=by
        dsimp [A,B,D,Q]
        simp only [abs_mul,abs_of_nonneg hCoeff]
        gcongr <;> exact abs_real_inner_le_norm _ _
      _=_:=by unfold C;field_simp;ring
  have E:C=((n:ℝ)*((n:ℝ)+5))*‖x‖^(-(n:ℝ)-1)/euclideanSurfaceMass n:=by
    unfold C
    rw [radialWeight_eq,show (n:ℝ)*((n:ℝ)+5)*(‖x‖^(-(n:ℝ))/euclideanSurfaceMass n)/‖x‖=
      (n:ℝ)*((n:ℝ)+5)*(‖x‖^(-(n:ℝ))/‖x‖)/euclideanSurfaceMass n by ring,
      ←Real.rpow_sub_one (norm_ne_zero_iff.mpr hx)]
  rw [←E]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro w
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simpa only [Real.norm_eq_abs] using hbound w u v

private theorem scaled_hessian_apply {n:ℕ}(f:E n→ℝ)(hf:ContDiff ℝ ∞ f)
    (A b:ℝ)(x u v:E n):
    fderiv ℝ (fderiv ℝ (fun y=>A*f (b • y))) x u v=
      A*fderiv ℝ (fderiv ℝ f) (b • x) (b • u) (b • v):=by
  let L:E n→L[ℝ]E n:=b • ContinuousLinearMap.id ℝ (E n)
  let g:=fun y:E n=>A*f (L y)
  have hL(y:E n):L y=b • y:=rfl
  have hg:ContDiff ℝ ∞ g:=contDiff_const.mul (hf.comp L.contDiff)
  have hfirst(y:E n):fderiv ℝ g y v=A*fderiv ℝ f (L y) (L v):=by
    have H:=(((hf.differentiable (by simp) (L y)).hasFDerivAt.comp y L.hasFDerivAt).const_mul A).fderiv
    change fderiv ℝ g y=_ at H
    rw [H]
    rfl
  have h1:ContDiff ℝ ∞ (fun y=>fderiv ℝ f y (L v)):=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have H:=(((h1.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_mul A).fderiv
  change fderiv ℝ (fun y=>A*fderiv ℝ f (L y) (L v)) x=_ at H
  change fderiv ℝ (fderiv ℝ g) x u v=_
  rw [←fderiv_apply_fixed ((hg.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x) v u,
    funext hfirst,H]
  change A*fderiv ℝ (fun y=>fderiv ℝ f y (L v)) (L x) (L u)=_
  rw [fderiv_apply_fixed ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (L x))]
  rfl

/-- Simultaneous dilation of the puncture radius and argument
preserves the literal cutoff transition and scales the Newton
kernel by its true homogeneous power. -/
theorem cutGamma_exact_scaling {n:ℕ}{ε:ℝ}(hε:0<ε)(x:E n):
    cutGamma ε x=ε^((2:ℝ)-n)*cutGamma 1 (ε⁻¹ • x):=by
  have hnorm:‖ε⁻¹ • x‖=ε⁻¹*‖x‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε)]
  have harg:cutArg ε x=cutArg 1 (ε⁻¹ • x):=by
    unfold cutArg
    rw [hnorm]
    field_simp
  have hG:gamma n x=ε^((2:ℝ)-n)*gamma n (ε⁻¹ • x):=by
    rw [gamma_eq,gamma_eq,hnorm,Real.mul_rpow (inv_nonneg.mpr hε.le) (norm_nonneg _),
      Real.inv_rpow hε.le]
    field_simp [(Real.rpow_pos_of_pos hε _).ne']
  unfold cutGamma cutEta
  rw [harg]
  nth_rw 1 [hG]
  ring

private theorem cutGamma_scaled_hessian_norm {n:ℕ}{ε:ℝ}(hε:0<ε)(x:E n)
    {M:ℝ}(hM:0≤M)(hB:‖fderiv ℝ (fderiv ℝ (cutGamma (n:=n) 1)) (ε⁻¹ • x)‖≤M):
    ‖fderiv ℝ (fderiv ℝ (cutGamma ε)) x‖≤M*ε^(-(n:ℝ)):=by
  have hscale:cutGamma (n:=n) ε=fun y=>ε^((2:ℝ)-n)*cutGamma 1 (ε⁻¹ • y):=
    funext (cutGamma_exact_scaling hε)
  rw [hscale]
  have hE(u:E n):‖ε⁻¹ • u‖=ε⁻¹*‖u‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε)]
  have hPower:ε^((2:ℝ)-n)*ε⁻¹*ε⁻¹=ε^(-(n:ℝ)):=by
    rw [←Real.rpow_neg_one ε,←Real.rpow_add hε,←Real.rpow_add hε]
    congr 1
    ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [scaled_hessian_apply _ (cutGamma_smooth (n:=n) (by norm_num:0<(1:ℝ))),
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hε.le _)]
  have H:|fderiv ℝ (fderiv ℝ (cutGamma (n:=n) 1)) (ε⁻¹ • x) (ε⁻¹ • u) (ε⁻¹ • v)|≤
      M*‖ε⁻¹ • u‖*‖ε⁻¹ • v‖:=by
    let K:=fderiv ℝ (fderiv ℝ (cutGamma (n:=n) 1)) (ε⁻¹ • x)
    calc
      _≤‖K (ε⁻¹ • u)‖*‖ε⁻¹ • v‖:=(K (ε⁻¹ • u)).le_opNorm _
      _≤(‖K‖*‖ε⁻¹ • u‖)*‖ε⁻¹ • v‖:=
        mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
      _≤_:=by gcongr
  calc
    _≤ε^((2:ℝ)-n)*(M*‖ε⁻¹ • u‖*‖ε⁻¹ • v‖):=
      mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hε.le _)
    _=_:=by rw [hE,hE,←hPower];ring

/-- The true smooth puncture-cutoff Hessian has the singular order
-n uniformly for all positive cutoff scales, including the actual
transition shell. The local compact bound at unit scale is transported
by the exact second derivative scaling; outside the shell the
uncut Hessian formula applies. -/
theorem cutGamma_hessian_norm_bound {n:ℕ}(hn:3≤n):
    ∃C≥0,∀ε>0,∀x:E n,x≠0→
      ‖fderiv ℝ (fderiv ℝ (cutGamma ε)) x‖≤C*‖x‖^(-(n:ℝ)):=by
  have hs:0<euclideanSurfaceMass n:=euclideanSurfaceMass_pos (by omega)
  let K:=fderiv ℝ (fderiv ℝ (cutGamma (n:=n) 1))
  have hK:Continuous K:=(((cutGamma_smooth (n:=n) (by norm_num:0<(1:ℝ))).fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuous
  have hOp:Continuous (fun L:E n→L[ℝ]E n→L[ℝ]ℝ=>‖L‖):=@continuous_norm _ inferInstance
  have hNorm:Continuous (fun z:E n=>‖K z‖):=hOp.comp hK
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:E n) 2).exists_bound_of_continuousOn hNorm.continuousOn
  let B:=max M 0
  let C:=max (B*2^(n:ℝ)) (((n:ℝ)+1)/euclideanSurfaceMass n)
  have hB:0≤B:=le_max_right _ _
  refine ⟨C,le_trans (by positivity:0≤B*2^(n:ℝ)) (le_max_left _ _),?_⟩
  intro ε hε x hx
  have hr:0<‖x‖:=norm_pos_iff.mpr hx
  by_cases houter:2*ε<‖x‖
  · have hg:=(cutGamma_outer_germ hε houter).fderiv (𝕜:=ℝ)
    rw [hg.fderiv_eq]
    exact (gamma_hessian_norm_le hn hx).trans (by
      rw [show ((n:ℝ)+1)*‖x‖^(-(n:ℝ))/euclideanSurfaceMass n=
        (((n:ℝ)+1)/euclideanSurfaceMass n)*‖x‖^(-(n:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _))
  · have hxB:ε⁻¹ • x∈closedBall (0:E n) 2:=by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),inv_mul_eq_div]
      exact (div_le_iff₀ hε).mpr (le_of_not_gt houter)
    have hKx:‖K (ε⁻¹ • x)‖≤B:=by
      have J:=hM _ hxB
      rw [Real.norm_of_nonneg (norm_nonneg (K (ε⁻¹ • x)))] at J
      exact J.trans (le_max_left _ _)
    have H:=cutGamma_scaled_hessian_norm hε x hB hKx
    have hpow:ε^(-(n:ℝ))≤(‖x‖/2)^(-(n:ℝ)):=
      Real.rpow_le_rpow_of_nonpos (half_pos hr) (by linarith [le_of_not_gt houter]) (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hEq:(‖x‖/2)^(-(n:ℝ))=2^(n:ℝ)*‖x‖^(-(n:ℝ)):=by
      rw [Real.div_rpow hr.le (by norm_num:0≤(2:ℝ)),Real.rpow_neg (by norm_num:0≤(2:ℝ))]
      field_simp [(Real.rpow_pos_of_pos (by norm_num:0<(2:ℝ)) _).ne']
      ring
    rw [hEq] at hpow
    calc
      _≤B*ε^(-(n:ℝ)):=H
      _≤B*(2^(n:ℝ)*‖x‖^(-(n:ℝ))):=mul_le_mul_of_nonneg_left hpow hB
      _=(B*2^(n:ℝ))*‖x‖^(-(n:ℝ)):=by ring
      _≤_:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
