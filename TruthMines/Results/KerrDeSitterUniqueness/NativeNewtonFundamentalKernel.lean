/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.SphereMeasure.BallFlux
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! # The actual Newton fundamental kernel in dimension at least three

The signed normalization is that of the Euclidean Laplacian (not
its negative). All derivative statements concern the genuine
Fréchet derivative away from the origin. The kernel and its first
derivative are ordinarily locally integrable, despite the singularity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff BigOperators Laplacian RealInnerProductSpace
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

abbrev E (n:ℕ):=EuclideanSpace ℝ (Fin n)

def surfaceMass (n:ℕ):ℝ:=(surfaceMeasure n).real univ

theorem surfaceMass_pos {n:ℕ}(hn:0<n):0<surfaceMass n:=by
  have : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  have : Nontrivial (E n):=inferInstance
  unfold surfaceMass
  rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ (E n)=n by simp]
  exact mul_pos (by exact_mod_cast hn) (ENNReal.toReal_pos
    (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)

/-- Squared-radius presentation of the Newton kernel. -/
def gamma (n:ℕ)(x:E n):ℝ:=
  (((2:ℝ)-n)*surfaceMass n)⁻¹*(‖x‖^2)^(((2:ℝ)-n)/2)

def radialWeight (n:ℕ)(x:E n):ℝ:=
  (surfaceMass n)⁻¹*(‖x‖^2)^(-(n:ℝ)/2)

theorem gamma_eq (n:ℕ)(x:E n):
    gamma n x=‖x‖^((2:ℝ)-n)/(((2:ℝ)-n)*surfaceMass n):=by
  unfold gamma
  rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*((2-n)/2)=2-n by ring]
  ring

theorem radialWeight_eq (n:ℕ)(x:E n):
    radialWeight n x=‖x‖^(-(n:ℝ))/surfaceMass n:=by
  unfold radialWeight
  rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(-(n:ℝ)/2)=-(n:ℝ) by ring]
  ring

theorem radialWeight_nonneg {n:ℕ}(hn:0<n)(x:E n):0≤radialWeight n x:=by
  rw [radialWeight_eq]
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (surfaceMass_pos hn).le

theorem gamma_smoothAt {n:ℕ}{x:E n}(hx:x≠0):ContDiffAt ℝ ∞ (gamma n) x:=by
  unfold gamma
  exact contDiffAt_const.mul ((contDiffAt_id.norm_sq ℝ).rpow_const_of_ne
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))

theorem gamma_fderiv {n:ℕ}(hn:3≤n){x:E n}(hx:x≠0):
    fderiv ℝ (gamma n) x=radialWeight n x • innerSL ℝ x:=by
  have hN:(2:ℝ)-(n:ℝ)≠0:=by
    have h:(3:ℝ)≤n:=by exact_mod_cast hn
    linarith
  have hS:surfaceMass n≠0:=(surfaceMass_pos (by omega)).ne'
  have H:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p:=((2:ℝ)-n)/2) (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))).const_mul
      ((((2:ℝ)-n)*surfaceMass n)⁻¹)
  change fderiv ℝ (fun y:E n=>(((2:ℝ)-n)*surfaceMass n)⁻¹*(‖y‖^2)^(((2:ℝ)-n)/2)) x=_
  rw [H.fderiv]
  ext y
  simp only [smul_apply,smul_eq_mul,radialWeight,
    show ((2:ℝ)-n)/2-1=-(n:ℝ)/2 by ring]
  field_simp; ring

theorem radialWeight_fderiv {n:ℕ}(_hn:0<n){x:E n}(hx:x≠0):
    fderiv ℝ (radialWeight n) x=(-(n:ℝ)*radialWeight n x/‖x‖^2) • innerSL ℝ x:=by
  have hsq:‖x‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have H:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p:=-(n:ℝ)/2) (Or.inl hsq)).const_mul (surfaceMass n)⁻¹
  change fderiv ℝ (fun y:E n=>(surfaceMass n)⁻¹*(‖y‖^2)^(-(n:ℝ)/2)) x=_
  rw [H.fderiv]
  ext y
  simp only [smul_apply,smul_eq_mul,radialWeight,Real.rpow_sub_one hsq]
  ring

theorem gamma_fderiv_norm {n:ℕ}(hn:3≤n){x:E n}(hx:x≠0):
    ‖fderiv ℝ (gamma n) x‖=‖x‖^(1-(n:ℝ))/surfaceMass n:=by
  rw [gamma_fderiv hn hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (radialWeight_nonneg (by omega) x),
    innerSL_apply_norm,radialWeight_eq]
  have h:‖x‖^(1-(n:ℝ))=‖x‖^(-(n:ℝ))*‖x‖:=by
    rw [show (1:ℝ)-(n:ℝ)=-(n:ℝ)+1 by ring,Real.rpow_add (norm_pos_iff.mpr hx),Real.rpow_one]
  rw [h]
  ring

/-- Actual bilinear second derivative with its radial rank-one term. -/
theorem gamma_hessian_apply {n:ℕ}(hn:3≤n){x:E n}(hx:x≠0)(u v:E n):
    fderiv ℝ (fderiv ℝ (gamma n)) x u v=
      radialWeight n x*((inner ℝ u v)-(n:ℝ)/‖x‖^2*(inner ℝ x u)*(inner ℝ x v)):=by
  have H:fderiv ℝ (gamma n)=ᶠ[𝓝 x](fun y=>radialWeight n y • innerSL ℝ y):=by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x∈({0}:Set (E n))ᶜ from hx)] with y hy
    exact gamma_fderiv hn hy
  have hd:DifferentiableAt ℝ (radialWeight n) x:=by
    unfold radialWeight
    exact (differentiableAt_const _).mul
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt.rpow_const
        (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))))
  have hw:HasFDerivAt (radialWeight n)
      ((-(n:ℝ)*radialWeight n x/‖x‖^2) • innerSL ℝ x) x:=by
    rw [←radialWeight_fderiv (by omega : 0<n) hx]
    exact hd.hasFDerivAt
  have hd' := (hw.smul (innerSL ℝ (E:=E n)).hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>radialWeight n y • innerSL ℝ y) x=_ at hd'
  rw [H.fderiv_eq,hd']
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  change radialWeight n x*inner ℝ u v+(-(n:ℝ)*radialWeight n x/‖x‖^2*inner ℝ x u)*inner ℝ x v=_
  ring

theorem gamma_hessian_norm_le {n:ℕ}(hn:3≤n){x:E n}(hx:x≠0):
    ‖fderiv ℝ (fderiv ℝ (gamma n)) x‖≤
      ((n:ℝ)+1)*‖x‖^(-(n:ℝ))/surfaceMass n:=by
  have hR:0<‖x‖:=norm_pos_iff.mpr hx
  have hw:=radialWeight_nonneg (by omega:0<n) x
  have Ebound(u v:E n):
      |fderiv ℝ (fderiv ℝ (gamma n)) x u v|≤
        ((n:ℝ)+1)*radialWeight n x*‖u‖*‖v‖:=by
    rw [gamma_hessian_apply hn hx,abs_mul,abs_of_nonneg hw]
    have hs:0≤(n:ℝ)/‖x‖^2:=by positivity
    calc
      _≤radialWeight n x*(abs (inner ℝ u v)+(n:ℝ)/‖x‖^2*abs (inner ℝ x u)*abs (inner ℝ x v)):=by
        apply mul_le_mul_of_nonneg_left _ hw
        have H:=abs_sub (inner ℝ u v) ((n:ℝ)/‖x‖^2*(inner ℝ x u)*(inner ℝ x v))
        rw [abs_mul,abs_mul,abs_of_nonneg hs] at H
        exact H
      _≤radialWeight n x*(‖u‖*‖v‖+(n:ℝ)/‖x‖^2*(‖x‖*‖u‖)*(‖x‖*‖v‖)):=by
        gcongr
        · exact abs_real_inner_le_norm _ _
        · exact abs_real_inner_le_norm _ _
        · exact abs_real_inner_le_norm _ _
      _=_:=by field_simp;ring
  rw [show ((n:ℝ)+1)*‖x‖^(-(n:ℝ))/surfaceMass n=((n:ℝ)+1)*radialWeight n x by
    rw [radialWeight_eq];ring]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simpa only [Real.norm_eq_abs] using Ebound u v

/-- Laplace's equation holds off the actual singular point. -/
theorem gamma_laplacian_zero {n:ℕ}(hn:3≤n){x:E n}(hx:x≠0):
    Δ (gamma n) x=0:=by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (gamma n)
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  have E(i:Fin n):iteratedFDeriv ℝ 2 (gamma n) x
      ![EuclideanSpace.basisFun (Fin n) ℝ i,EuclideanSpace.basisFun (Fin n) ℝ i]=
      radialWeight n x*(1-(n:ℝ)/‖x‖^2*(x i)^2):=by
    rw [iteratedFDeriv_two_apply,gamma_hessian_apply hn hx]
    simp [pow_two,EuclideanSpace.inner_single_right]
  simp_rw [E,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [←EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp; ring

theorem gamma_locallyIntegrable {n:ℕ}(hn:3≤n):
    LocallyIntegrable (gamma n) (volume:Measure (E n)):=by
  have hdim:1≤Module.finrank ℝ (E n):=by simpa using (show 1≤n by omega)
  have hmeas:Measurable (gamma n):=by unfold gamma;fun_prop
  refine locallyIntegrable_of_norm_le_rpow (C:=|(((2:ℝ)-n)*surfaceMass n)⁻¹|) (α:=(n:ℝ)-2)
    hdim (by simp) ?_ hmeas.aestronglyMeasurable
  filter_upwards with x
  rw [gamma_eq,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_inv,show -((n:ℝ)-2)=2-n by ring,div_eq_mul_inv,mul_comm]

theorem gamma_fderiv_locallyIntegrable {n:ℕ}(hn:3≤n):
    LocallyIntegrable (fderiv ℝ (gamma n)) (volume:Measure (E n)):=by
  have : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  have : Nontrivial (E n):=inferInstance
  have hdim:1≤Module.finrank ℝ (E n):=by simpa using (show 1≤n by omega)
  refine locallyIntegrable_of_norm_le_rpow (C:=(surfaceMass n)⁻¹) (α:=(n:ℝ)-1) hdim (by simp) ?_
    (measurable_fderiv ℝ (gamma n)).aestronglyMeasurable
  filter_upwards [(volume:Measure (E n)).ae_ne 0] with x hx
  rw [gamma_fderiv_norm hn hx,show -((n:ℝ)-1)=1-n by ring,div_eq_mul_inv,mul_comm]

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
