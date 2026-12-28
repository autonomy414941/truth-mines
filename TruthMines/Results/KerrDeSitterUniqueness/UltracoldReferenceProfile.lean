/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldReferenceAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCoordinates
import Mathlib.Tactic

/-! The exact degenerate throat polar coefficients use the normalized
isothermal clock on the closed angular interval. No positive radial
factor is required in this construction. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real Filter
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
open ModelRealization

abbrev RefClock := PolarClock (t/3) (sqrt t)
theorem refClock_exists:Nonempty RefClock:=polarClock_exists (by positivity [t_pos])
variable (C:RefClock)
def q (y:ℝ):ℝ:=Polar.u C y
def W (y:ℝ):ℝ:=Polar.signedSin C y*sqrt (Polar.δ C y)
abbrev c := clockScale C
theorem c_pos:0<c C:=clockScale_pos C
theorem q_smooth:ContDiff ℝ ∞ (q C):=Polar.u_smooth C (by positivity [t_pos])
theorem delta_eq (y:ℝ):Polar.δ C y=1+B*(q C y)^2:=by
  unfold Polar.δ B q
  rw [sq_sqrt t_pos.le]
  ring
theorem W_smooth:ContDiff ℝ ∞ (W C):=by
  have d:ContDiff ℝ ∞ (Polar.δ C):=by
    have e:Polar.δ C=fun y=>1+B*(q C y)^2:=funext (delta_eq C)
    rw [e]
    have h:=q_smooth C
    fun_prop
  exact (Polar.signedSin_smooth C (by positivity [t_pos])).mul
    (d.sqrt (fun y=>(Polar.δ_pos C (by positivity [t_pos]) y).ne'))
theorem W_pos {y:ℝ}(hy:y∈Ioo 0 π):0<W C y:=by
  unfold W
  rw [Polar.sine_factor C]
  exact mul_pos (mul_pos (sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    (Polar.quotient_pos C (by positivity [t_pos]) (Ioo_subset_Icc_self hy)))
    (sqrt_pos.mpr (Polar.δ_pos C (by positivity [t_pos]) y))
theorem W_sq (y:ℝ):(W C y)^2=A (q C y):=by
  unfold W A
  rw [mul_pow,Polar.sine_sq,sq_sqrt (Polar.δ_pos C (by positivity [t_pos]) y).le,delta_eq]
  rfl
theorem W_ends:W C 0=0 ∧ W C π=0:=by
  constructor
  · simp [W,Polar.sine_factor]
  · simp [W,Polar.sine_factor]
theorem q_rate (y:ℝ):HasDerivAt (q C) (-c C*W C y) y:=by
  convert Polar.u_rate C y using 1
  · rfl
  · unfold W
    ring

theorem A_rate (z:ℝ):HasDerivAt A (A' z) z:=by
  have d:=hasDerivAt_id z
  unfold A A'
  convert ((d.pow 2).const_sub 1).mul (((d.pow 2).const_mul B).const_add 1) using 1
  · ext x; simp [Pi.mul_apply,Pi.pow_apply]
  · simp [Pi.pow_apply,mul_assoc]
    left
    ring
theorem A'_rate (z:ℝ):HasDerivAt A' (A'' z) z:=by
  have d:=hasDerivAt_id z
  unfold A' A''
  convert ((d.const_mul (-2)).mul (((d.pow 2).const_mul B).const_add 1)).add
    (((d.pow 2).const_sub 1).mul (d.const_mul (2*B))) using 1
  · ext x; simp [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  · norm_num [Pi.pow_apply];ring
theorem P_rate (z:ℝ):HasDerivAt P (P' z) z:=by
  unfold P P'
  convert (((hasDerivAt_id z).pow 2).const_mul t).const_add 1 using 1
  · ext x; simp [Pi.pow_apply]
  · norm_num [Pi.pow_apply];ring
theorem T_rate (z:ℝ):HasDerivAt T (T' z) z:=by
  unfold T T'
  convert (hasDerivAt_id z).mul ((((hasDerivAt_id z).pow 2).const_mul t).div_const 3 |>.const_sub 1) using 1
  · ext x; simp [Pi.mul_apply,Pi.pow_apply]
  · norm_num [Pi.pow_apply];ring

theorem W_rate {y:ℝ}(hy:y∈Ioo 0 π):HasDerivAt (W C) (-(c C)*A' (q C y)/2) y:=by
  have h:=((W_smooth C).differentiable (by simp) y).hasDerivAt
  have e:(fun y=>W C y^2)=A ∘ q C:=funext (W_sq C)
  have hd:2*W C y*deriv (W C) y=A' (q C y)*(-c C*W C y):=by
    have d:HasDerivAt (fun y=>W C y^2) _ y:=h.pow 2
    rw [e] at d
    simpa using d.unique ((A_rate (q C y)).comp y (q_rate C y))
  have hW:W C y≠0:=(W_pos C hy).ne'
  convert h using 1
  apply mul_left_cancel₀ hW
  linear_combination -hd/2

theorem W_deriv_closed : EqOn (deriv (W C)) (fun y=>-c C*A' (q C y)/2) (Icc 0 π):=by
  have e:EqOn (deriv (W C)) (fun y=>-c C*A' (q C y)/2) (Ioo 0 π):=fun y hy=>(W_rate C hy).deriv
  have a:Continuous (deriv (W C)):=(contDiff_infty_iff_deriv.mp (W_smooth C)).2.continuous
  have b:Continuous (fun y=>-c C*A' (q C y)/2):=by
    have h:= (q_smooth C).continuous
    unfold A'
    fun_prop
  exact e.of_subset_closure a.continuousOn b.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo pi_pos.ne])
theorem W_rates_axes:deriv (W C) 0=c C*(1+B) ∧ deriv (W C) π= -c C*(1+B):=by
  have h0:=W_deriv_closed C (show (0:ℝ)∈Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
  have hπ:=W_deriv_closed C (show π∈Icc 0 π from ⟨pi_pos.le,le_rfl⟩)
  change deriv (W C) 0= -c C*A' (q C 0)/2 at h0
  change deriv (W C) π= -c C*A' (q C π)/2 at hπ
  unfold q at h0 hπ
  rw [Polar.u_zero] at h0
  rw [Polar.u_pi] at hπ
  constructor <;> unfold A' at * <;> linarith
theorem W_second {y:ℝ}(hy:y∈Ioo 0 π):
    deriv (deriv (W C)) y= -2*(c C)^2*t*P (q C y)*W C y:=by
  have e:deriv (W C)=ᶠ[𝓝 y] fun z=>-c C*A' (q C z)/2:=by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using (W_rate C hz).deriv
  rw [e.deriv_eq]
  have d:=(((A'_rate (q C y)).comp y (q_rate C y)).const_mul (-c C)).div_const 2
  change HasDerivAt (fun z=>-c C*A' (q C z)/2) _ y at d
  rw [d.deriv,A_second]
  ring

variable (Λ:ℝ)
def refH (y:ℝ):ℝ:=K Λ*A (q C y)/P (q C y)
def refv (y:ℝ):ℝ:=sqrt (K Λ)*Polar.quotient C y*sqrt (Polar.δ C y)/sqrt (P (q C y))
def refExp (y:ℝ):ℝ:=c C*sqrt (r2 Λ*P (q C y))
def refa (y:ℝ):ℝ:=log (refExp C Λ y)
def refY (y:ℝ):ℝ:= -2*sqrt t*K Λ*T (q C y)/P (q C y)
def refU (y:ℝ):ℝ:=log (refH C Λ y)
def refj (y:ℝ):ℝ:=2*sqrt t*c C*W C y/P (q C y)

theorem refExp_pos (hΛ:0<Λ)(y:ℝ):0<refExp C Λ y:=by
  unfold refExp
  exact mul_pos (c_pos C) (sqrt_pos.mpr (mul_pos (r2_pos hΛ) (P_pos _)))
theorem exp_refa (hΛ:0<Λ)(y:ℝ):exp (refa C Λ y)=refExp C Λ y:=exp_log (refExp_pos C Λ hΛ y)
theorem refExp_sq (hΛ:0<Λ)(y:ℝ):refExp C Λ y^2=(c C)^2*r2 Λ*P (q C y):=by
  unfold refExp
  rw [mul_pow,sq_sqrt (mul_pos (r2_pos hΛ) (P_pos _)).le]
  ring
theorem W_equation (hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):
    deriv (deriv (W C)) y= -2*Λ*(refExp C Λ y)^2*W C y:=by
  rw [W_second C hy,refExp_sq C Λ hΛ]
  unfold r2
  field_simp [hΛ.ne']

theorem refv_pos (hΛ:0<Λ){y:ℝ}(hy:y∈Icc 0 π):0<refv C Λ y:=by
  unfold refv
  exact div_pos (mul_pos (mul_pos (sqrt_pos.mpr (K_pos hΛ))
    (Polar.quotient_pos C (by positivity [t_pos]) hy))
    (sqrt_pos.mpr (Polar.δ_pos C (by positivity [t_pos]) y))) (sqrt_pos.mpr (P_pos _))
theorem refv_sq (hΛ:0<Λ)(y:ℝ):
    (sin y*refv C Λ y)^2=refH C Λ y:=by
  have e:sin y*refv C Λ y=sqrt (K Λ)*W C y/sqrt (P (q C y)):=by
    unfold refv W
    rw [Polar.sine_factor C]
    ring
  rw [e,div_pow,mul_pow,sq_sqrt (K_pos hΛ).le,W_sq,sq_sqrt (P_pos _).le]
  rfl
theorem refH_pos (hΛ:0<Λ){y:ℝ}(hy:y∈Ioo 0 π):0<refH C Λ y:=by
  rw [←refv_sq C Λ hΛ]
  exact sq_pos_of_pos (mul_pos (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (refv_pos C Λ hΛ (Ioo_subset_Icc_self hy)))

theorem refY_axes (hΛ:0<Λ):refY C Λ 0= -sqrt t/Λ ∧ refY C Λ π=sqrt t/Λ:=by
  have h0:q C 0=1:=Polar.u_zero C
  have hπ:q C π= -1:=Polar.u_pi C
  unfold refY
  rw [h0,hπ]
  unfold T P
  have k:=endpoint_spin hΛ
  field_simp [hΛ.ne',show 1+t≠0 by linarith [t_pos]] at k
  constructor
  · field_simp [hΛ.ne',show 1+t≠0 by linarith [t_pos]]
    linear_combination -sqrt t*k
  · field_simp [hΛ.ne',show 1+t≠0 by linarith [t_pos]]
    linear_combination sqrt t*k

theorem refa_smooth (hΛ:0<Λ):ContDiff ℝ ∞ (refa C Λ):=by
  have h:ContDiff ℝ ∞ (fun y=>r2 Λ*P (q C y)):=by
    have qd:=q_smooth C
    unfold P
    fun_prop
  have e:ContDiff ℝ ∞ (refExp C Λ):=contDiff_const.mul (h.sqrt (fun y=>(mul_pos (r2_pos hΛ) (P_pos _)).ne'))
  exact e.log (fun y=>(refExp_pos C Λ hΛ y).ne')
theorem refv_smooth (_hΛ:0<Λ):ContDiff ℝ ∞ (refv C Λ):=by
  have d:ContDiff ℝ ∞ (Polar.δ C):=by
    rw [show Polar.δ C=fun y=>1+B*(q C y)^2 from funext (delta_eq C)]
    have h:=q_smooth C
    fun_prop
  have p:ContDiff ℝ ∞ (P ∘ q C):=by
    have h:=q_smooth C
    change ContDiff ℝ ∞ (fun y=>P (q C y))
    unfold P
    fun_prop
  exact (contDiff_const.mul (Polar.quotient_smooth C (by positivity [t_pos])) |>.mul
    (d.sqrt (fun y=>(Polar.δ_pos C (by positivity [t_pos]) y).ne'))).div
    (p.sqrt (fun y=>(P_pos _).ne')) (fun y=>(sqrt_pos.mpr (P_pos _)).ne')
theorem refY_smooth:ContDiff ℝ ∞ (refY C Λ):=by
  have h:=q_smooth C
  unfold refY T P
  apply ContDiff.div (by fun_prop) (by fun_prop)
  intro y
  exact (P_pos _).ne'

theorem refv_axes (hΛ:0<Λ):
    refv C Λ 0=refExp C Λ 0 ∧ refv C Λ π=refExp C Λ π:=by
  have h : sqrt (K Λ)*(1+B)=sqrt (r2 Λ)*(1+t):=by
    have d: (sqrt (K Λ)*(1+B))^2=(sqrt (r2 Λ)*(1+t))^2:=by
      rw [mul_pow,mul_pow,sq_sqrt (K_pos hΛ).le,sq_sqrt (r2_pos hΛ).le,axis_scale_sq hΛ]
    have x:0<sqrt (K Λ)*(1+B):=mul_pos (sqrt_pos.mpr (K_pos hΛ)) (by positivity [B_nn])
    have y:0<sqrt (r2 Λ)*(1+t):=mul_pos (sqrt_pos.mpr (r2_pos hΛ)) (by positivity [t_pos])
    nlinarith
  have q0:q C 0=1:=Polar.u_zero C
  have qπ:q C π= -1:=Polar.u_pi C
  have b:(t/3)*(sqrt t)^2=B:=by rw [sq_sqrt t_pos.le];unfold B;ring
  have z0:Polar.quotient C 0=c C*sqrt (1+B):=(Polar.quotient_zero C).trans
    (congrArg (fun s:ℝ=>c C*sqrt (1+s)) b)
  have zπ:Polar.quotient C π=c C*sqrt (1+B):=(Polar.quotient_pi C).trans
    (congrArg (fun s:ℝ=>c C*sqrt (1+s)) b)
  have s:sqrt (1+B)*sqrt (1+B)=1+B:=by rw [←sq,sq_sqrt (by positivity [B_nn])]
  have v0:refv C Λ 0=c C*sqrt (K Λ)*(1+B)/sqrt (1+t):=by
    unfold refv
    rw [z0,delta_eq,q0,P]
    norm_num
    linear_combination c C*sqrt (K Λ)/sqrt (1+t)*s
  have vπ:refv C Λ π=c C*sqrt (K Λ)*(1+B)/sqrt (1+t):=by
    unfold refv
    rw [zπ,delta_eq,qπ,P]
    norm_num
    linear_combination c C*sqrt (K Λ)/sqrt (1+t)*s
  have eq:c C*sqrt (K Λ)*(1+B)/sqrt (1+t)=c C*sqrt (r2 Λ*(1+t)):=by
    rw [sqrt_mul (r2_pos hΛ).le]
    have h1:0<1+t:=by positivity [t_pos]
    have x:sqrt (1+t)^2=1+t:=sq_sqrt h1.le
    have d:sqrt (K Λ)*(1+B)=sqrt (r2 Λ)*sqrt (1+t)^2:=by rw [x,h]
    rw [show c C*sqrt (K Λ)*(1+B)=c C*(sqrt (K Λ)*(1+B)) by ring,d]
    field_simp [sqrt_pos.mpr h1 |>.ne']
  constructor
  · rw [v0,eq,refExp,q0,P]
    norm_num
  · rw [vπ,eq,refExp,qπ,P]
    norm_num

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
