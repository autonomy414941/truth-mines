/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonFundamentalKernel
import Mathlib.Tactic

/-! # Smooth puncture cutoffs of the Newton kernel

The actual squared-radius transition removes the singularity.
Both the value and the real Fréchet derivative defects are confined
to a small ball and have their literal Newton power bounds.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

variable {n:ℕ}

def cutArg (ε:ℝ)(x:E n):ℝ:=(‖x‖^2-ε^2)/(3*ε^2)
def cutEta (ε:ℝ)(x:E n):ℝ:=Real.smoothTransition (cutArg ε x)
def cutGamma (ε:ℝ)(x:E n):ℝ:=cutEta ε x*gamma n x

theorem cutArg_smooth (ε:ℝ):ContDiff ℝ ∞ (cutArg (n:=n) ε):=
  ((contDiff_id.norm_sq ℝ).sub contDiff_const).div_const _

theorem cutEta_smooth (ε:ℝ):ContDiff ℝ ∞ (cutEta (n:=n) ε):=
  Real.smoothTransition.contDiff.comp (cutArg_smooth ε)

theorem cutEta_bounds (ε:ℝ)(x:E n):0≤cutEta ε x∧cutEta ε x≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem cutEta_zero {ε:ℝ}(hε:0<ε){x:E n}(hx:‖x‖≤ε):cutEta ε x=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  unfold cutArg
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [norm_nonneg x]

theorem cutEta_one {ε:ℝ}(hε:0<ε){x:E n}(hx:2*ε≤‖x‖):cutEta ε x=1:=by
  apply Real.smoothTransition.one_of_one_le
  unfold cutArg
  apply (le_div_iff₀ (by positivity:0<3*ε^2)).mpr
  nlinarith [norm_nonneg x]

theorem cutGamma_zero_germ {ε:ℝ}(hε:0<ε){x:E n}(hx:‖x‖<ε):
    cutGamma ε=ᶠ[𝓝 x](fun _=>0):=by
  filter_upwards [(isOpen_Iio.preimage continuous_norm).mem_nhds hx] with y hy
  simp [cutGamma,cutEta_zero hε hy.le]

theorem cutGamma_outer_germ {ε:ℝ}(hε:0<ε){x:E n}(hx:2*ε<‖x‖):
    cutGamma ε=ᶠ[𝓝 x]gamma n:=by
  filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hx] with y hy
  simp [cutGamma,cutEta_one hε hy.le]

theorem cutGamma_smooth {ε:ℝ}(hε:0<ε):ContDiff ℝ ∞ (cutGamma (n:=n) ε):=by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx:x=0
  · exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (cutGamma_zero_germ hε (by simpa [hx] using hε))
  · exact (cutEta_smooth ε).contDiffAt.mul (gamma_smoothAt hx)

private theorem cutArg_deriv (ε:ℝ)(x:E n):
    fderiv ℝ (cutArg ε) x=(2/(3*ε^2)) • innerSL ℝ x:=by
  have H:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (ε^2)).const_mul (3*ε^2)⁻¹
  have hEq:cutArg ε=(fun z:E n=>(3*ε^2)⁻¹*(‖z‖^2-ε^2)):=by
    funext z;unfold cutArg;ring
  rw [hEq,H.fderiv]
  ext y
  simp only [smul_apply,smul_eq_mul]
  ring

private theorem cutEta_deriv (ε:ℝ)(x:E n):
    fderiv ℝ (cutEta ε) x=
      (deriv Real.smoothTransition (cutArg ε x)*(2/(3*ε^2))) • innerSL ℝ x:=by
  have hD:HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (cutArg ε x)) (cutArg ε x):=
    ((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt
  have hA:HasFDerivAt (cutArg ε) (fderiv ℝ (cutArg ε) x) x:=
    ((cutArg_smooth ε).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (Real.smoothTransition∘cutArg ε) x=_
  rw [(hD.comp_hasFDerivAt x hA).fderiv,cutArg_deriv]
  ext y
  simp only [smul_apply,smul_eq_mul]
  ring

theorem exists_cutEta_deriv_inverse_bound:
    ∃C≥0,∀ε>0,∀x:E n,x≠0→‖fderiv ℝ (cutEta ε) x‖≤C/‖x‖:=by
  obtain ⟨M,hM,hD⟩:=exists_bound_deriv_smoothTransition
  refine ⟨(8/3)*M,by positivity,?_⟩
  intro ε hε x hx
  have hr:0<‖x‖:=norm_pos_iff.mpr hx
  by_cases he:2*ε<‖x‖
  · have H:cutEta ε=ᶠ[𝓝 x](fun _=>1):=by
      filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds he] with y hy
      exact cutEta_one hε hy.le
    rw [H.fderiv_eq,fderiv_const_apply,norm_zero]
    positivity
  rw [cutEta_deriv,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤2/(3*ε^2) by positivity),innerSL_apply_norm]
  calc
    _≤M*(2/(3*ε^2))*‖x‖:=by gcongr;exact hD _
    _≤(8/3)*M/‖x‖:=by
      apply (le_div_iff₀ hr).mpr
      have hsq:‖x‖^2≤4*ε^2:=by
        have H:=pow_le_pow_left₀ (norm_nonneg x) (le_of_not_gt he) 2
        nlinarith
      calc
        M*(2/(3*ε^2))*‖x‖*‖x‖=M*(2/(3*ε^2))*‖x‖^2:=by ring
        _≤M*(2/(3*ε^2))*(4*ε^2):=by gcongr
        _=_:=by field_simp;ring

def valueConstant (n:ℕ):ℝ:=|(((2:ℝ)-n)*euclideanSurfaceMass n)⁻¹|

theorem gamma_abs (x:E n):|gamma n x|=valueConstant n*‖x‖^((2:ℝ)-n):=by
  rw [gamma_eq,div_eq_mul_inv,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),valueConstant,mul_comm]

/-- The defects have the same singular powers as the Newton value
and gradient, with constants independent of the cutoff scale. -/
theorem cutGamma_defect_bounds (hn:3≤n):
    ∃A≥0,∃B≥0,∀ε>0,∀x:E n,x≠0→
      |gamma n x-cutGamma ε x|≤A*‖x‖^((2:ℝ)-n)∧
      ‖fderiv ℝ (gamma n) x-fderiv ℝ (cutGamma ε) x‖≤B*‖x‖^(1-(n:ℝ)):=by
  obtain ⟨C,hC,hD⟩:=exists_cutEta_deriv_inverse_bound (n:=n)
  let A:=valueConstant n
  let B:ℝ:=(euclideanSurfaceMass n)⁻¹+A*C
  have hA:0≤A:=abs_nonneg _
  have hS:0<euclideanSurfaceMass n:=euclideanSurfaceMass_pos (by omega)
  have hB:0≤B:=by unfold B;positivity
  refine ⟨A,hA,B,hB,?_⟩
  intro ε hε x hx
  have hη:=cutEta_bounds ε x
  have hval:|1-cutEta ε x|≤1:=by rw [abs_of_nonneg (sub_nonneg.mpr hη.2)];linarith [hη.1]
  refine ⟨?_,?_⟩
  · rw [show gamma n x-cutGamma ε x=(1-cutEta ε x)*gamma n x by unfold cutGamma;ring,abs_mul,gamma_abs]
    exact (mul_le_mul_of_nonneg_right hval (by positivity : 0≤valueConstant n*‖x‖^((2:ℝ)-n))).trans_eq (one_mul _)
  have hcut:fderiv ℝ (cutGamma ε) x=cutEta ε x • fderiv ℝ (gamma n) x+gamma n x • fderiv ℝ (cutEta ε) x:=by
    unfold cutGamma
    exact fderiv_mul ((cutEta_smooth ε).differentiable (by simp) x)
      ((gamma_smoothAt hx).differentiableAt (by simp))
  rw [hcut,show fderiv ℝ (gamma n) x-(cutEta ε x • fderiv ℝ (gamma n) x+gamma n x • fderiv ℝ (cutEta ε) x)=
    (1-cutEta ε x) • fderiv ℝ (gamma n) x-gamma n x • fderiv ℝ (cutEta ε) x by module]
  calc
    _≤‖(1-cutEta ε x) • fderiv ℝ (gamma n) x‖+‖gamma n x • fderiv ℝ (cutEta ε) x‖:=norm_sub_le _ _
    _≤‖fderiv ℝ (gamma n) x‖+abs (gamma n x)*(C/‖x‖):=by
      simp only [norm_smul,Real.norm_eq_abs]
      gcongr
      · exact mul_le_of_le_one_left (norm_nonneg _) hval
      · exact hD ε hε x hx
    _=_:=by
      rw [gamma_fderiv_norm hn hx,gamma_abs]
      change ‖x‖^(1-(n:ℝ))/euclideanSurfaceMass n+A*‖x‖^((2:ℝ)-n)*(C/‖x‖)=B*‖x‖^(1-(n:ℝ))
      have E:‖x‖^((2:ℝ)-n)/‖x‖=‖x‖^(1-(n:ℝ)):=by
        rw [←Real.rpow_sub_one (norm_ne_zero_iff.mpr hx)]
        congr 1;ring
      unfold B
      calc
        _=‖x‖^(1-(n:ℝ))/euclideanSurfaceMass n+A*C*(‖x‖^((2:ℝ)-n)/‖x‖):=by ring
        _=_:=by rw [E];ring

/-- Both smooth cutoff quantities are globally bounded for each
fixed positive cutoff radius. -/
theorem cutGamma_bounded (hn:3≤n){ε:ℝ}(hε:0<ε):
    ∃M≥0,∀x:E n,|cutGamma ε x|≤M∧‖fderiv ℝ (cutGamma ε) x‖≤M:=by
  obtain ⟨A,hA,B,hB,hdef⟩:=cutGamma_defect_bounds hn
  let P:=valueConstant n*ε^((2:ℝ)-n)
  let Q:=((euclideanSurfaceMass n)⁻¹+B)*ε^(1-(n:ℝ))
  have hS:0<euclideanSurfaceMass n:=euclideanSurfaceMass_pos (by omega)
  have hP:0≤P:=by unfold P valueConstant;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  refine ⟨P+Q,by positivity,?_⟩
  intro x
  by_cases hx:‖x‖<ε
  · have H:=cutGamma_zero_germ hε hx
    rw [H.eq_of_nhds,H.fderiv_eq,fderiv_const_apply,norm_zero,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hr:ε≤‖x‖:=le_of_not_gt hx
  have hx₀:x≠0:=norm_pos_iff.mp (hε.trans_le hr)
  have hN:(3:ℝ)≤n:=by exact_mod_cast hn
  have hv:‖x‖^((2:ℝ)-n)≤ε^((2:ℝ)-n):=Real.rpow_le_rpow_of_nonpos hε hr (by linarith)
  have hd:‖x‖^(1-(n:ℝ))≤ε^(1-(n:ℝ)):=Real.rpow_le_rpow_of_nonpos hε hr (by linarith)
  refine ⟨?_,?_⟩
  · have V:|cutGamma ε x|≤P:=by
      rw [cutGamma,abs_mul,abs_of_nonneg (cutEta_bounds ε x).1,gamma_abs]
      have hV:0≤valueConstant n:=abs_nonneg _
      exact ((mul_le_mul_of_nonneg_right (cutEta_bounds ε x).2 (by positivity : 0≤valueConstant n*‖x‖^((2:ℝ)-n))).trans_eq (one_mul _)).trans
        (mul_le_mul_of_nonneg_left hv hV)
    linarith
  · have D:‖fderiv ℝ (cutGamma ε) x‖≤Q:=by
      calc
        _=‖fderiv ℝ (gamma n) x-(fderiv ℝ (gamma n) x-fderiv ℝ (cutGamma ε) x)‖:=by abel_nf
        _≤‖fderiv ℝ (gamma n) x‖+‖fderiv ℝ (gamma n) x-fderiv ℝ (cutGamma ε) x‖:=norm_sub_le _ _
        _≤‖x‖^(1-(n:ℝ))/euclideanSurfaceMass n+B*‖x‖^(1-(n:ℝ)):=by
          rw [gamma_fderiv_norm hn hx₀]
          gcongr
          exact (hdef ε hε x hx₀).2
        _= ((euclideanSurfaceMass n)⁻¹+B)*‖x‖^(1-(n:ℝ)):=by ring
        _≤Q:=mul_le_mul_of_nonneg_left hd (by positivity)
    linarith

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end
