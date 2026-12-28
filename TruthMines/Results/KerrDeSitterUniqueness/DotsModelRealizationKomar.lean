/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationIsometryArea
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Actual signed Komar angular momentum for every interior slice.

The calculation uses the frozen integrand, including the actual
shift derivative. Explicit polar primitives evaluate the exact
integrals at both poles, with the static and negative-spin cases
included. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

theorem partialX_eq_deriv {f : OrbitPt→ℝ} {x y : ℝ} (hf : DifferentiableAt ℝ f (x,y)) :
    pderivOrbitX f (x,y)=deriv (fun t:ℝ=>f (t,y)) x := by
  have H : HasDerivAt (fun t:ℝ=>(t,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have D := hf.hasFDerivAt.comp_hasDerivAt x H
  exact D.deriv.symm

namespace Kerr

variable (P : SubextremalKerrDeSitterParams)

def dragR (z t : ℝ) :=
  P.a*((P.Λ/3)*((t^2+P.a^2)*(t^2+P.a^2*z^2))+2*P.M*t)/
    (xi P*((t^2+P.a^2)*(t^2+P.a^2*z^2))+2*P.M*t*P.a^2*(1-z^2))

def dragRDen (z t : ℝ) := xi P*((t^2+P.a^2)*(t^2+P.a^2*z^2)) + 2*P.M*t*P.a^2*(1-z^2)

theorem dragR_derivative (z t : ℝ) (h : dragRDen P z t≠0) :
    HasDerivAt (dragR P z)
      (2*P.M*P.a*(1+(P.Λ/3)*P.a^2*z^2)*
        ((t^2+P.a^2)*(t^2+P.a^2*z^2)-2*t^2*((t^2+P.a^2)+(t^2+P.a^2*z^2))) /
          (dragRDen P z t)^2) t := by
  let K : ℝ→ℝ := fun r=>(r^2+P.a^2)*(r^2+P.a^2*z^2)
  let k' := 2*t*((t^2+P.a^2)+(t^2+P.a^2*z^2))
  have dK : HasDerivAt K k' t := by
    have e := (((hasDerivAt_id t).pow 2).add_const (P.a^2)).mul
      (((hasDerivAt_id t).pow 2).add_const (P.a^2*z^2))
    apply e.congr_deriv
    simp only [Pi.pow_apply,id_eq,k']
    ring
  have dN : HasDerivAt (fun r=>P.a*((P.Λ/3)*K r+2*P.M*r))
      (P.a*((P.Λ/3)*k'+2*P.M)) t := by
    convert (((dK.const_mul (P.Λ/3)).add ((hasDerivAt_id t).const_mul (2*P.M))).const_mul P.a) using 1 <;> simp
  have dA : HasDerivAt (dragRDen P z)
      (xi P*k'+2*P.M*P.a^2*(1-z^2)) t := by
    convert (dK.const_mul (xi P)).add ((hasDerivAt_id t).const_mul (2*P.M*P.a^2*(1-z^2))) using 1
    · funext r
      simp only [dragRDen,K,Pi.add_apply,id_eq]
      ring
    · simp
  change HasDerivAt (fun r=>P.a*((P.Λ/3)*K r+2*P.M*r)/dragRDen P z r) _ t
  apply (dN.div dA h).congr_deriv
  simp only [K,k']
  unfold dragRDen
  congr 1
  unfold xi kdsXiScalar
  ring

variable (C : RadialClock P) (D : AngleClock P)

theorem drag_rate (x y : ℝ) :
    pderivOrbitX (drag P C D) (x,y) =
      (2*P.M*P.a*Δu P D (x,y)*
        (R P C (x,y)*sig P C D (x,y)-2*(r P C (x,y))^2*(R P C (x,y)+sig P C D (x,y)))/
          (A P C D (x,y))^2) * (clockScale C*Radial.signedRoot P C x) := by
  let z := Polar.u D y
  have EA (t : ℝ) : dragRDen P z (Radial.r P C t) = A P C D (t,y) := by
    rw [A_identity]
    unfold dragRDen R sig r u z
    ring
  have hA : dragRDen P z (Radial.r P C x)≠0 := by
    rw [EA]
    exact (A_pos P C D (x,y)).ne'
  have E : (fun t=>drag P C D (t,y)) = dragR P z ∘ Radial.r P C := by
    funext t
    change drag P C D (t,y) = dragR P z (Radial.r P C t)
    unfold drag
    rw [←EA]
    unfold dragR dragRDen N R sig r u z
    congr 1
    ring
  have d := (dragR_derivative P z (Radial.r P C x) hA).comp x (Radial.r_rate P C x)
  rw [partialX_eq_deriv (x:=x) (y:=y) ((drag_smooth P C D).differentiable (by simp) _),E,d.deriv,EA]
  rfl

def komarPrimitive (r b z : ℝ) :=
  z*((3*r^2+b^2)+(b^2-r^2)*z^2)/(r^2+b^2*z^2)

theorem primitive_derivative {r b z : ℝ} (hr : 0<r) :
    HasDerivAt (komarPrimitive r b)
      (-(1-z^2)*((r^2+b^2)*(r^2+b^2*z^2)-2*r^2*((r^2+b^2)+(r^2+b^2*z^2))) /
        (r^2+b^2*z^2)^2) z := by
  have hden : r^2+b^2*z^2≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  have dnum := (hasDerivAt_id z).mul (((hasDerivAt_id z).pow 2).const_mul (b^2-r^2) |>.const_add (3*r^2+b^2))
  have dden := ((hasDerivAt_id z).pow 2).const_mul (b^2) |>.const_add (r^2)
  apply (dnum.div dden hden).congr_deriv
  simp only [Pi.pow_apply,Pi.mul_apply,id_eq]
  congr 1
  ring

theorem primitive_one {r b : ℝ} (hr : 0<r) : komarPrimitive r b 1 = 2 := by
  have h : r^2+b^2≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg _)).ne'
  unfold komarPrimitive
  norm_num
  field_simp [h]
  ring
theorem primitive_neg_one {r b : ℝ} (hr : 0<r) : komarPrimitive r b (-1) = -2 := by
  have h : r^2+b^2≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg _)).ne'
  unfold komarPrimitive
  norm_num
  field_simp [h]
  ring

theorem U_eq (p : OrbitPt) : sin p.1*u₀ P C D p =
      Radial.signedRoot P C p.1*sqrt (Δu P D p)*sqrt (sig P C D p)/(xi P*sqrt (A P C D p)) := by
  rw [Radial.root_factor P C]; unfold u₀; ring

theorem integrand_eq (x y : ℝ) (hx : x∈Ioo 0 π) :
    (μ P C D)⁻¹*(sin y*v₀ P C D (x,y))^3/(sin x*u₀ P C D (x,y))*
      pderivOrbitX (drag P C D) (x,y) =
    (2*P.M*P.a/(xi P)^2) * deriv (fun t=>komarPrimitive (Radial.r P C x) P.a (Polar.u D t)) y := by
  let p : OrbitPt := (x,y)
  have hp : p.1∈Ioo 0 π := hx
  have hr := (Radial.r_pos P C x)
  have hF := (primitive_derivative (r:=Radial.r P C x) (b:=P.a) (z:=Polar.u D y) hr).comp y (Polar.u_rate D y)
  change _ = (2*P.M*P.a/(xi P)^2)*deriv (komarPrimitive (Radial.r P C x) P.a ∘ Polar.u D) y
  rw [hF.deriv,U_eq P C D (x,y),V_eq P C D (x,y),drag_rate]
  have hroot := (Radial.root_pos P C hx).ne'
  have ha := (sqrt_pos.mpr (A_pos P C D p)).ne'
  have hs := (sqrt_pos.mpr (sig_pos P C D p)).ne'
  have hd := (sqrt_pos.mpr (Δu_pos P D p)).ne'
  have hxi := (xi_pos P).ne'
  have hA : (sqrt (A P C D p))^2 = A P C D p := sq_sqrt (A_pos P C D p).le
  have hS : (sqrt (sig P C D p))^2 = sig P C D p := sq_sqrt (sig_pos P C D p).le
  have hD : (sqrt (Δu P D p))^2 = Δu P D p := sq_sqrt (Δu_pos P D p).le
  have hv : (Polar.signedSin D y)^2 = 1-(u P D p)^2 := Polar.sine_sq D y
  have eq : (μ P C D)⁻¹=clockScale D/clockScale C := by unfold μ; rw [inv_div]
  rw [eq]
  change _ = (2*P.M*P.a/(xi P)^2) *
    ((-(1-(u P D p)^2)*(R P C p*sig P C D p-2*(r P C p)^2*(R P C p+sig P C D p))/(sig P C D p)^2) *
      (-(clockScale D*Polar.signedSin D y*sqrt (Δu P D p))))
  have hSc := (clockScale_pos C).ne'
  -- First cancel the nonzero radial speed and the common lapse factors.
  calc
    _ = (2*P.M*P.a/(xi P)^2)*clockScale D*
          (Polar.signedSin D y)^3 * sqrt (Δu P D p) *
          (R P C p*sig P C D p-2*(r P C p)^2*(R P C p+sig P C D p))/(sig P C D p)^2 := by
      rw [←hA,←hS,←hD]
      simp only [sqrt_sq (sqrt_nonneg _)]
      field_simp [hroot,ha,hs,hd,hxi,hSc]
      ring
    _ = _ := by
      rw [show (Polar.signedSin D y)^3=(Polar.signedSin D y)*(1-(u P D p)^2) by
        rw [←hv]; ring]
      ring

theorem komar (hEin : ∀ q∈exteriorRectDomain4,∀ α β, ricci4 (modelMetric P C D) q α β =
    P.Λ*modelMetric P C D q α β) {x : ℝ} (hx : x∈Ioo 0 π) :
    (realized P C D hEin).komarAngularMomentumSlice x=P.komarAngularMomentum := by
  change -(1/8:ℝ)*∫ y in (0:ℝ)..π,(μ P C D)⁻¹*(sin y*v₀ P C D (x,y))^3/
    (sin x*u₀ P C D (x,y))*pderivOrbitX (drag P C D) (x,y) = _
  simp_rw [integrand_eq P C D x _ hx]
  rw [intervalIntegral.integral_const_mul]
  have hr := Radial.r_pos P C x
  have hden (z : ℝ) : (Radial.r P C x)^2+P.a^2*z^2≠0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  have hF : ContDiff ℝ ∞ (komarPrimitive (Radial.r P C x) P.a) := by
    unfold komarPrimitive
    exact (show ContDiff ℝ ∞ (fun z:ℝ=>z*((3*(Radial.r P C x)^2+P.a^2)+(P.a^2-(Radial.r P C x)^2)*z^2)) from by fun_prop).div
      (by fun_prop) hden
  have hs := hF.comp (Polar.u_smooth D (div_nonneg P.Λ_pos.le (by norm_num)))
  change -(1/8:ℝ)*((2*P.M*P.a/(xi P)^2)*
    ∫ y in (0:ℝ)..π,deriv (komarPrimitive (Radial.r P C x) P.a ∘ Polar.u D) y)=_
  rw [intervalIntegral.integral_deriv_eq_sub (fun y _=>hs.differentiable (by simp) y)
    ((hs.continuous_deriv (by simp)).intervalIntegrable _ _)]
  simp only [Function.comp_apply,Polar.u_pi,Polar.u_zero,primitive_neg_one hr,primitive_one hr]
  unfold SubextremalKerrDeSitterParams.komarAngularMomentum xi
  ring

end Kerr

namespace Nariai
variable (Q : KerrNariaiParams) (C : AngleClock Q)

def komarPrimitive (z : ℝ) := z*(1-polConst Q*z^2)/(1+spinSq Q*z^2)
def komarCoeff : ℝ := 2*Q.s_p*radiusSq Q*(1+spinSq Q)^2/(xi Q)^2

theorem primitive_derivative (z : ℝ) :
    HasDerivAt (komarPrimitive Q)
      ((1-z^2)*(1+polConst Q*spinSq Q*z^2)/(1+spinSq Q*z^2)^2) z := by
  have hden : (1+spinSq Q*z^2)≠0 := by unfold spinSq; positivity
  have dnum := (hasDerivAt_id z).mul (((hasDerivAt_id z).pow 2).const_mul (polConst Q) |>.const_sub 1)
  have dden := ((hasDerivAt_id z).pow 2).const_mul (spinSq Q) |>.const_add 1
  apply (dnum.div dden hden).congr_deriv
  have h : 3*polConst Q+spinSq Q = 1-polConst Q*spinSq Q := by
    unfold polConst spinSq
    field_simp
    ring
  simp only [Pi.pow_apply,Pi.mul_apply,id_eq]
  congr 1
  linear_combination -z^2*h

theorem primitive_one : komarPrimitive Q 1=2/(3+spinSq Q) := by
  unfold komarPrimitive polConst spinSq
  norm_num
  field_simp
  ring
theorem primitive_neg_one : komarPrimitive Q (-1)= -2/(3+spinSq Q) := by
  unfold komarPrimitive polConst spinSq
  norm_num
  field_simp
  ring

theorem drag_rate (x y : ℝ) : pderivOrbitX (drag Q) (x,y) =
    -(2*Q.s_p/(radiusSq Q*(1+spinSq Q)^2*sqrt (factorB Q)))*sin x := by
  rw [partialX_eq_deriv (x:=x) (y:=y) ((drag_smooth Q).differentiable (by simp) _)]
  exact ((hasDerivAt_cos x).const_mul (2*Q.s_p/(radiusSq Q*(1+spinSq Q)^2*sqrt (factorB Q)))).deriv.trans (by ring)

theorem integrand_eq (x y : ℝ) (hx : x∈Ioo 0 π) :
    (μ Q C)⁻¹*(sin y*v₀ Q C (x,y))^3/(sin x*u₀ Q C (x,y))*
      pderivOrbitX (drag Q) (x,y) =
      komarCoeff Q * deriv (fun t=>komarPrimitive Q (Polar.u C t)) y := by
  have hF := (primitive_derivative Q (Polar.u C y)).comp y (Polar.u_rate C y)
  change _ = komarCoeff Q*deriv (komarPrimitive Q ∘ Polar.u C) y
  rw [hF.deriv,V_eq Q C (x,y),drag_rate]
  have hx0 := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have hr := (radiusSq_pos Q).ne'
  have hR := (R_pos Q).ne'
  have hxi := (xi_pos Q).ne'
  have hp : (1+spinSq Q)≠0 := by unfold spinSq; positivity
  have hpv : (1+spinSq Q*(u Q C y)^2)≠0 := by unfold spinSq; positivity
  have hs := (sqrt_pos.mpr (sig_pos Q C y)).ne'
  have hd := (sqrt_pos.mpr (Δu_pos Q C y)).ne'
  have hb := (sqrt_pos.mpr (factorB_pos Q)).ne'
  have hS : (sqrt (sig Q C y))^2 = sig Q C y := sq_sqrt (sig_pos Q C y).le
  have hD : (sqrt (Δu Q C y))^2 = Δu Q C y := sq_sqrt (Δu_pos Q C y).le
  have hV : (Polar.signedSin C y)^2 = 1-(u Q C y)^2 := Polar.sine_sq C y
  change _ = komarCoeff Q * (((1-(u Q C y)^2)*Δu Q C y/
    (1+spinSq Q*(u Q C y)^2)^2) * (-(clockScale C*Polar.signedSin C y*sqrt (Δu Q C y))))
  unfold μ u₀ uP
  rw [inv_inv]
  calc
    _ = -(2*Q.s_p*clockScale C*(Polar.signedSin C y)^3*(R Q)^4*
        (sqrt (Δu Q C y))^3/
        ((xi Q)^2*(sqrt (sig Q C y))^4*radiusSq Q*(1+spinSq Q)^2)) := by
      field_simp [hx0,hr,hR,hxi,hp,hs,hb]
    _ = _ := by
      rw [show (sqrt (sig Q C y))^4=(sig Q C y)^2 by
        calc _ = ((sqrt (sig Q C y))^2)^2 := by ring
          _ = _ := by rw [hS],
        show (sqrt (Δu Q C y))^3=sqrt (Δu Q C y)*Δu Q C y by
          calc _ = sqrt (Δu Q C y)*(sqrt (Δu Q C y))^2 := by ring
            _ = _ := by rw [hD],
        show (Polar.signedSin C y)^3=Polar.signedSin C y*(1-(u Q C y)^2) by rw [←hV]; ring]
      unfold komarCoeff R sig
      field_simp [hr,hxi,hp,hpv]

theorem komar (hEin : ∀ q∈exteriorRectDomain4,∀ α β, ricci4 (modelMetric Q C) q α β =
    Q.Λ*modelMetric Q C q α β) {x : ℝ} (hx : x∈Ioo 0 π) :
    (realized Q C hEin).komarAngularMomentumSlice x=Q.komarAngularMomentum := by
  change -(1/8:ℝ)*∫ y in (0:ℝ)..π,(μ Q C)⁻¹*(sin y*v₀ Q C (x,y))^3/
    (sin x*u₀ Q C (x,y))*pderivOrbitX (drag Q) (x,y)=_
  simp_rw [integrand_eq Q C x _ hx]
  rw [intervalIntegral.integral_const_mul]
  have hF : ContDiff ℝ ∞ (komarPrimitive Q) := by
    unfold komarPrimitive
    exact (show ContDiff ℝ ∞ (fun z:ℝ=>z*(1-polConst Q*z^2)) from by fun_prop).div
      (by fun_prop) (fun z=>by unfold spinSq; positivity)
  have hs := hF.comp (Polar.u_smooth C (polConst_pos Q).le)
  change -(1/8:ℝ)*(komarCoeff Q * ∫ y in (0:ℝ)..π,deriv (komarPrimitive Q ∘ Polar.u C) y)=_
  rw [intervalIntegral.integral_deriv_eq_sub (fun y _=>hs.differentiable (by simp) y)
    ((hs.continuous_deriv (by simp)).intervalIntegrable _ _)]
  simp only [Function.comp_apply,Polar.u_pi,Polar.u_zero,primitive_neg_one,primitive_one]
  unfold komarCoeff radiusSq KerrNariaiParams.komarAngularMomentum
  rw [xi_eq]
  have h1 : (3+spinSq Q)≠0 := by unfold spinSq; positivity
  have h2 : (1+spinSq Q)≠0 := by unfold spinSq; positivity
  have h3 : (3-spinSq Q)≠0 := by linarith [spinSq_lt_one Q]
  change _ = 3*Q.s_p*(1-spinSq Q)/(Q.Λ*(3-spinSq Q)^2)
  field_simp [h1,h2,h3,Q.Λ_pos.ne']
  ring

end Nariai
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
