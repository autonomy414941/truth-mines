/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldReferenceFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The regularized reference logarithmic density and its exact
second derivative; the common axial log sine is canceled before
taking the boundary comparison. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
variable (C:RefClock)(Λ:ℝ)

def refReg (y:ℝ):ℝ:=refa C Λ y+log (refv C Λ y)

theorem refReg_smoothAt (hΛ:0<Λ){y:ℝ}(hy:y∈Icc 0 π):ContDiffAt ℝ ∞ (refReg C Λ) y:=
  (refa_smooth C Λ hΛ).contDiffAt.add ((refv_smooth C Λ hΛ).contDiffAt.log (refv_pos C Λ hΛ hy).ne')

theorem refV_eq (y:ℝ):sin y*refv C Λ y=sqrt (K Λ)*W C y/sqrt (P (q C y)):=by
  unfold refv W
  rw [ModelRealization.Polar.sine_factor C]
  ring

theorem refReg_identity (hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):
    refReg C Λ y=log (c C*sqrt (r2 Λ)*sqrt (K Λ))+log (W C y)-log (sin y):=by
  have hv:=refv_pos C Λ hΛ (Ioo_subset_Icc_self hy)
  have hs:=sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have h:refExp C Λ y*(sin y*refv C Λ y)=c C*sqrt (r2 Λ)*sqrt (K Λ)*W C y:=by
    rw [refV_eq C Λ]
    unfold refExp
    rw [sqrt_mul (r2_pos hΛ).le]
    field_simp [(sqrt_pos.mpr (P_pos _)).ne']
  have e:=congrArg log h
  rw [log_mul (refExp_pos C Λ hΛ y).ne' (mul_pos hs hv).ne',
    log_mul hs.ne' hv.ne',log_mul (mul_pos (mul_pos (c_pos C) (sqrt_pos.mpr (r2_pos hΛ)))
      (sqrt_pos.mpr (K_pos hΛ))).ne' (W_pos C hy).ne'] at e
  unfold refReg refa
  linarith

theorem refReg_rate (hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):
    HasDerivAt (refReg C Λ) (deriv (W C) y/W C y-cos y/sin y) y:=by
  have eg:refReg C Λ=ᶠ[𝓝 y] fun z=>log (c C*sqrt (r2 Λ)*sqrt (K Λ))+log (W C z)-log (sin z):=by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using refReg_identity C Λ hΛ hz
  have d:=((((W_smooth C).differentiable (by simp) y).hasDerivAt.log (W_pos C hy).ne').const_add (log (c C*sqrt (r2 Λ)*sqrt (K Λ)))).sub
    ((hasDerivAt_sin y).log (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne')
  exact d.congr_of_eventuallyEq eg

theorem refReg_second (hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):
    deriv (deriv (refReg C Λ)) y=
      -(1/4)*((refUrate C y)^2+(refj C y)^2)-Λ*(refExp C Λ y)^2+1/(sin y)^2:=by
  have e:deriv (refReg C Λ)=ᶠ[𝓝 y] fun z=>deriv (W C) z/W C z-cos z/sin z:=by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using (refReg_rate C Λ hΛ hz).deriv
  rw [e.deriv_eq]
  have dW:=((contDiff_infty_iff_deriv.mp (W_smooth C)).2.differentiable (by simp) y).hasDerivAt
  have d:HasDerivAt (W C) (deriv (W C) y) y:=((W_smooth C).differentiable (by simp) y).hasDerivAt
  have D:= (dW.div d (W_pos C hy).ne').sub
    ((hasDerivAt_cos y).div (hasDerivAt_sin y) (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne')
  change HasDerivAt (fun z=>deriv (W C) z/W C z-cos z/sin z) _ y at D
  rw [D.deriv,W_equation C Λ hΛ hy]
  have h:=ref_energy_identity C Λ hΛ hy
  have s:=sin_sq_add_cos_sq y
  field_simp [(W_pos C hy).ne',(sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'] at h ⊢
  linear_combination (sin y)^2*h+4*(W C y)^2*s

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
