/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic

/-! Exact support inequality in the upper-half-plane metric
(du^2+e^{-2u}dY^2). The proof uses the hyperboloid differential
in a moving reference orthonormal frame, not a sign assumption on
the two compared solutions. -/
@[expose] public noncomputable section
open Set Real
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison.Hyperbolic

def hc (z v:ℝ):ℝ := (z^2+v^2+1)/(2*z)
def ha (z v:ℝ):ℝ := hc z v-z⁻¹
def hb (z v:ℝ):ℝ := v/z
def radius (z v:ℝ):ℝ:=sqrt ((ha z v)^2+(hb z v)^2)
def gamma:ℝ→ℝ:=dslope arsinh 0
def ξa (z v:ℝ):ℝ:=gamma (radius z v)*ha z v
def ξb (z v:ℝ):ℝ:=gamma (radius z v)*hb z v

theorem hc_ge_one {z v:ℝ}(hz:0<z):1≤hc z v:=by
  unfold hc
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (z-1),sq_nonneg v]
theorem ha_hb_norm {z v:ℝ}(hz:z≠0):hc z v^2=1+ha z v^2+hb z v^2:=by
  unfold ha hb hc
  field_simp [hz]
  ring
theorem radius_sq (z v:ℝ):radius z v^2=(ha z v)^2+(hb z v)^2:=sq_sqrt (by positivity)
theorem radius_identity {z v:ℝ}(hz:z≠0):hc z v^2=1+radius z v^2:=by
  rw [radius_sq,ha_hb_norm hz]
  ring
theorem hc_cosh {z v:ℝ}(hz:0<z):cosh (arsinh (radius z v))=hc z v:=by
  rw [cosh_arsinh,←radius_identity hz.ne',sqrt_sq (zero_le_one.trans (hc_ge_one hz))]
theorem gamma_zero:gamma 0=1:=by
  unfold gamma
  rw [dslope_same,(hasDerivAt_arsinh 0).deriv]
  norm_num
theorem gamma_formula {s:ℝ}(hs:s≠0):gamma s=arsinh s/s:=by
  unfold gamma
  rw [dslope_of_ne _ hs]
  simp [slope_def_field]
theorem gamma_cont:Continuous gamma:=by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases h:s=0
  · subst s
    exact continuousAt_dslope_same.mpr (Real.differentiable_arsinh 0)
  · exact (continuousAt_dslope_of_ne h).mpr Real.continuous_arsinh.continuousAt

theorem coords_zero {z v:ℝ}(hz:0<z)(hr:radius z v=0):z=1 ∧ v=0:=by
  have h := radius_sq z v
  rw [hr] at h
  have ha0:ha z v=0:=by nlinarith [sq_nonneg (hb z v)]
  have hb0:hb z v=0:=by nlinarith [sq_nonneg (ha z v)]
  have hc1:hc z v=1:=by
    have e:=radius_identity (z:=z) (v:=v) hz.ne'
    rw [hr] at e
    nlinarith [e,hc_ge_one (z:=z) (v:=v) hz]
  unfold hb at hb0
  have v0: v=0:=(div_eq_zero_iff.mp hb0).resolve_right hz.ne'
  unfold ha at ha0
  rw [hc1] at ha0
  have z1:z=1:=by
    field_simp [hz.ne'] at ha0
    linarith
  exact ⟨z1,v0⟩

theorem radial_coeff (d:ℝ)(hd:0≤d):
    0≤cosh d*sinh d-d ∧ cosh d*sinh d-d≤sinh d^2:=by
  have s0:sinh d≥0:=sinh_nonneg_iff.mpr hd
  have C1:1≤cosh d:=one_le_cosh _
  constructor
  · have h:=self_le_sinh_iff.mpr hd
    nlinarith [mul_nonneg (sub_nonneg.mpr C1) s0]
  · have hh : sinh d*(cosh d-sinh d)≤d:=by
      rw [cosh_sub_sinh,sinh_eq]
      have e:exp d*exp (-d)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
      have f:exp (-d)*exp (-d)=exp (-2*d):=by rw [←exp_add];congr 1;ring
      have g:=add_one_le_exp (-2*d)
      nlinarith [e,f,g]
    nlinarith

theorem direction_energy {C0 R d α β ω l:ℝ}
    (hC:C0=cosh d)(hR:R=sinh d)(hd:0≤d):
    α^2+β^2+2*(α*l+β*d*ω)≤(l+α)^2+(C0*β+R*ω)^2:=by
  subst C0 R
  obtain ⟨h0,h1⟩:=radial_coeff d hd
  have h:=cosh_sq_sub_sinh_sq d
  nlinarith [mul_nonneg h0 (sq_nonneg (β+ω)),
    mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (sq_nonneg β) (sq_nonneg ω)),
    sq_nonneg l]

theorem two_frame_norm (n m X Y:ℝ)(hn:n^2+m^2=1):
    X^2+Y^2=(n*X+m*Y)^2+(-m*X+n*Y)^2:=by
  linear_combination -(X^2+Y^2)*(hn)

theorem moving_frame_energy (n m nd md u j C0 R l:ℝ)
    (hn:n^2+m^2=1)(hnd:n*nd+m*md=0)(hCR:C0^2-R^2=1):
    let cd:=R*l+u*R*n+j*R*m
    let ad:=C0*l*n+R*nd+u*C0+j*R*m
    let bd:=C0*l*m+R*md+j*C0-j*R*n
    let α:=u*n+j*m
    let β:=-u*m+j*n
    let ω:=n*md-m*nd-j;
    -cd^2+ad^2+bd^2=(l+α)^2+(C0*β+R*ω)^2:=by
  dsimp only
  let a:=C0*l*n+R*nd+u*C0+j*R*m
  let b:=C0*l*m+R*md+j*C0-j*R*n
  have x:n*a+m*b=C0*(l+u*n+j*m):=by
    unfold a b
    linear_combination C0*l*hn+R*hnd
  have y:-m*a+n*b=C0*(-u*m+j*n)+R*(n*md-m*nd-j):=by
    unfold a b
    linear_combination -R*j*hn
  change -_+a^2+b^2=_
  rw [add_assoc,two_frame_norm n m a b hn,x,y]
  linear_combination (l+u*n+j*m)^2*hCR

theorem tangent_first_variation (n m nd md u j d l:ℝ)
    (hn:n^2+m^2=1)(hnd:n*nd+m*md=0):
    u*(l*n+d*nd+j*d*m)+j*(l*m+d*md-j*d*n)=
      (u*n+j*m)*l+(-u*m+j*n)*d*(n*md-m*nd-j):=by
  linear_combination (u*nd+j*md)*d*(-hn)+(u*n+j*m)*d*hnd

/-- Exact norm of the moving-frame coordinate derivative. -/
theorem coordinate_energy {z:ℝ}(v u j U J:ℝ)(hz:z≠0):
    let C0:=hc z v
    let a:=ha z v
    let b:=hb z v
    let cd:=(a-v*b)*U+v*J-u*a-j*b
    let ad:=cd+(U-u)/z
    let bd:=J-j/z-b*U;
    -(cd+u*a+j*b)^2+(ad+u*C0+j*b)^2+(bd+j*C0-j*a)^2=U^2+J^2:=by
  dsimp only
  unfold ha hb hc
  field_simp [hz]
  ring

theorem ξa_ge_log {z v:ℝ}(hz:0<z):log z≤ξa z v:=by
  let R:=radius z v
  by_cases hR:R=0
  · obtain ⟨rfl,rfl⟩:=coords_zero hz hR
    norm_num [ξa,ha,hc]
  have R0:0<R:=lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hR)
  let d:=arsinh R
  let n:=ha z v/R
  have hn:n^2≤1:=by
    have h:ha z v^2≤R^2:=by rw [radius_sq]; nlinarith [sq_nonneg (hb z v)]
    unfold n
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos R0)).2 (by simpa using h)
  have hn':-1≤n ∧ n≤1:=by
    have := abs_le.mpr (show -1≤n ∧ n≤1 by constructor <;> nlinarith)
    exact abs_le.mp this
  have hs:sinh d=R:=sinh_arsinh _
  have hc':cosh d=hc z v:=hc_cosh hz
  have hlin:cosh d-n*sinh d=1/z:=by
    rw [hs,hc']
    unfold n ha
    field_simp [hR,hz.ne']
    ring
  have E:=convexOn_exp.2 (mem_univ d) (mem_univ (-d))
    (show 0≤(1-n)/2 by linarith [hn'.2])
    (show 0≤(1+n)/2 by linarith [hn'.1])
    (show (1-n)/2+(1+n)/2=1 by ring)
  simp only [smul_eq_mul] at E
  have eL:(1-n)/2*d+(1+n)/2*(-d)= -d*n:=by ring
  have eR:(1-n)/2*exp d+(1+n)/2*exp (-d)=cosh d-n*sinh d:=by
    rw [Real.cosh_eq,Real.sinh_eq]
    ring
  rw [eL,eR,hlin] at E
  have hExp:=Real.log_le_log (exp_pos _) E
  rw [Real.log_exp,one_div,Real.log_inv] at hExp
  unfold ξa
  rw [show radius z v=R from rfl,gamma_formula hR]
  change log z≤d/R*ha z v
  unfold n at hExp
  calc
    log z≤d*(ha z v/R):=by linarith
    _=d/R*ha z v:=by ring

theorem gamma_abs_mul (a:ℝ):gamma |a| * a=arsinh a:=by
  rcases le_or_gt 0 a with h|h
  · rw [abs_of_nonneg h]
    by_cases z:a=0
    · simp [z]
    · rw [gamma_formula z]
      field_simp [z]
  · rw [abs_of_neg h,gamma_formula (neg_ne_zero.mpr h.ne),arsinh_neg]
    field_simp [h.ne]

theorem ξa_vertical {z:ℝ}(hz:0<z):ξa z 0=log z:=by
  have a:ha z 0=sinh (log z):=by
    rw [sinh_eq,exp_log hz,exp_neg,exp_log hz]
    unfold ha hc
    field_simp [hz.ne']
    ring
  have b:hb z 0=0:=by simp [hb]
  have r:radius z 0=|ha z 0|:=by rw [radius,b];simp [sqrt_sq_eq_abs]
  rw [ξa,r,gamma_abs_mul,a,arsinh_sinh]

theorem ξb_vertical (z:ℝ):ξb z 0=0:=by simp [ξb,hb]

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison.Hyperbolic
