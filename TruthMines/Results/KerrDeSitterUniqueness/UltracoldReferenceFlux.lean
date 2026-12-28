/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldReferenceProfile
import Mathlib.Tactic

/-! Exact throat equations and finite reference fluxes. Multiplying
the singular axial logarithmic derivative by the positive reference
weight gives a smooth expression at both axes. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real Filter
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
variable (C:RefClock)(Λ:ℝ)

def refUrate (y:ℝ):ℝ:=-c C*W C y*(A' (q C y)/A (q C y)-P' (q C y)/P (q C y))
def fluxU (y:ℝ):ℝ:= -c C*(A' (q C y)-A (q C y)*P' (q C y)/P (q C y))
def fluxJ (y:ℝ):ℝ:=W C y*refj C y

theorem qA_pos {y:ℝ}(hy:y∈Ioo 0 π):0<A (q C y):=by rw [←W_sq C];exact sq_pos_of_pos (W_pos C hy)
theorem fluxU_eq {y:ℝ}(hy:y∈Ioo 0 π):fluxU C y=W C y*refUrate C y:=by
  unfold fluxU refUrate
  have w:=W_sq C y
  field_simp [(qA_pos C hy).ne',(P_pos _).ne']
  linear_combination c C*(A' (q C y)*P (q C y)-A (q C y)*P' (q C y))*w

theorem refH_rate (_hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):
    HasDerivAt (refH C Λ) (refH C Λ y*refUrate C y) y:=by
  have da:HasDerivAt (fun y=>A (q C y)) (A' (q C y)*(-c C*W C y)) y:=
    (A_rate _).comp y (q_rate C y)
  have dp:HasDerivAt (fun y=>P (q C y)) (P' (q C y)*(-c C*W C y)) y:=
    (P_rate _).comp y (q_rate C y)
  have d:HasDerivAt (refH C Λ) _ y:=(da.const_mul (K Λ)).div dp (P_pos _).ne'
  convert d using 1
  unfold refH refUrate
  field_simp [(qA_pos C hy).ne',(P_pos _).ne']
  ring

theorem refU_rate (hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):HasDerivAt (refU C Λ) (refUrate C y) y:=by
  have d:HasDerivAt (refU C Λ) _ y:=(refH_rate C Λ hΛ hy).log (refH_pos C Λ hΛ hy).ne'
  convert d using 1
  field_simp [(refH_pos C Λ hΛ hy).ne']

theorem refY_rate (y:ℝ):HasDerivAt (refY C Λ) (refH C Λ y*refj C y) y:=by
  have dt:HasDerivAt (fun y=>T (q C y)) (T' (q C y)*(-c C*W C y)) y:=
    (T_rate _).comp y (q_rate C y)
  have dp:HasDerivAt (fun y=>P (q C y)) (P' (q C y)*(-c C*W C y)) y:=
    (P_rate _).comp y (q_rate C y)
  have d:HasDerivAt (refY C Λ) _ y:=(dt.const_mul (-2*sqrt t*K Λ)).div dp (P_pos _).ne'
  convert d using 1
  unfold refH refj
  field_simp [(P_pos _).ne']
  linear_combination -sqrt t*K Λ*c C*W C y*(primitive_identity (q C y))

theorem fluxU_axes : fluxU C 0=2*deriv (W C) 0 ∧ fluxU C π=2*deriv (W C) π:=by
  obtain ⟨d0,dπ⟩:=W_rates_axes C
  have q0:q C 0=1:=ModelRealization.Polar.u_zero C
  have qπ:q C π= -1:=ModelRealization.Polar.u_pi C
  unfold fluxU A A'
  constructor
  · rw [q0,d0]
    norm_num
    ring
  · rw [qπ,dπ]
    norm_num
    ring
theorem fluxJ_axes:fluxJ C 0=0 ∧ fluxJ C π=0:=by
  unfold fluxJ
  rw [(W_ends C).1,(W_ends C).2]
  simp

theorem fluxU_smooth:ContDiff ℝ ∞ (fluxU C):=by
  have hd:ContDiff ℝ ∞ (fun y=>P (q C y)):=by
    have h:=q_smooth C
    unfold P
    fun_prop
  have h:=q_smooth C
  unfold fluxU A A' P'
  apply contDiff_const.mul
  exact (by
    apply ContDiff.sub (by fun_prop)
    exact ContDiff.div (by fun_prop) hd (fun y=>(P_pos _).ne'))
theorem fluxJ_smooth:ContDiff ℝ ∞ (fluxJ C):=by
  have hd:ContDiff ℝ ∞ (fun y=>P (q C y)):=by
    have h:=q_smooth C
    unfold P
    fun_prop
  unfold fluxJ refj
  exact (W_smooth C).mul ((contDiff_const.mul (W_smooth C)).div hd (fun y=>(P_pos _).ne'))

theorem fluxJ_H (y:ℝ):fluxJ C y=2*sqrt t*c C*A (q C y)/P (q C y):=by
  unfold fluxJ refj
  rw [←W_sq C]
  ring
theorem fluxJ_rate (hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):
    HasDerivAt (fluxJ C) (fluxJ C y*refUrate C y) y:=by
  have e:fluxJ C=fun y=>2*sqrt t*c C/K Λ*refH C Λ y:=by
    funext y
    rw [fluxJ_H C]
    unfold refH
    field_simp [(K_pos hΛ).ne',(P_pos _).ne']
  rw [e]
  convert (refH_rate C Λ hΛ hy).const_mul (2*sqrt t*c C/K Λ) using 1
  ring

theorem fluxU_rate (hΛ:0<Λ)(y:ℝ):
    HasDerivAt (fluxU C) (-W C y*(refj C y)^2-2*Λ*W C y*(refExp C Λ y)^2) y:=by
  have da:HasDerivAt (fun y=>A (q C y)) (A' (q C y)*(-c C*W C y)) y:=
    (A_rate _).comp y (q_rate C y)
  have dap:HasDerivAt (fun y=>A' (q C y)) (A'' (q C y)*(-c C*W C y)) y:=
    (A'_rate _).comp y (q_rate C y)
  have dp:HasDerivAt (fun y=>P (q C y)) (P' (q C y)*(-c C*W C y)) y:=
    (P_rate _).comp y (q_rate C y)
  have dpp:HasDerivAt (fun y=>P' (q C y)) (2*t*(-c C*W C y)) y:=
    (q_rate C y).const_mul (2*t)
  have d:HasDerivAt (fluxU C) _ y:=(dap.sub ((da.mul dpp).div dp (P_pos _).ne')).const_mul (-c C)
  convert d using 1
  have t2:=sq_sqrt t_pos.le
  rw [A_second,refExp_sq C Λ hΛ]
  unfold refj r2
  rw [div_pow,mul_pow,mul_pow,mul_pow,t2,W_sq]
  simp only [Pi.mul_apply]
  field_simp [hΛ.ne',(P_pos _).ne']
  linear_combination (c C)^2*W C y*(euler_identity (q C y))

theorem ref_energy_identity (hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):
    (refUrate C y)^2+(refj C y)^2=
      4*(deriv (W C) y/W C y)^2+4*Λ*(refExp C Λ y)^2:=by
  have w:=W_sq C y
  have t2:=sq_sqrt t_pos.le
  rw [(W_rate C hy).deriv,refExp_sq C Λ hΛ]
  unfold refUrate refj r2
  field_simp [hΛ.ne',(P_pos _).ne',(qA_pos C hy).ne',(W_pos C hy).ne']
  -- reduce the positive powers of W by its exact polynomial identity
  rw [show (W C y)^4=(A (q C y))^2 by rw [←w];ring]
  rw [show (sqrt t)^2=t from t2]
  rw [w]
  linear_combination 4*(c C)^2*(A (q C y))^3*(k_identity (q C y))

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
