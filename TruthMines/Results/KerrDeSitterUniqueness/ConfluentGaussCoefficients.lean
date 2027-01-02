module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-! # The actual constant-radius Gauss polynomial has no NUT term -/

public section
open Set
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem constant_radius_gauss_coefficients {r L D K a:ℝ}(hr:r≠0)(ha:0<a)
    (h:∀t∈Ioo (-a) a,L*(r^3-3*r*t^2)-D*(3*r^2*t-t^3)-K*(t^2-r^2)=0):
    L=0 ∧ D=0 ∧ K=0:=by
  have h0:=h 0 ⟨by linarith,ha⟩
  have h1:=h (a/2) ⟨by linarith,by linarith⟩
  have h2:=h (-a/2) ⟨by linarith,by linarith⟩
  have h3:=h (a/4) ⟨by linarith,by linarith⟩
  have h4:=h (-a/4) ⟨by linarith,by linarith⟩
  have d:a^3*D=0:=by linear_combination (16/3:ℝ)*(h1-h2-2*(h3-h4))
  have d0:D=0:=(mul_eq_zero.mp d).resolve_left (pow_ne_zero 3 ha.ne')
  have c0:r^2*(r*L+K)=0:=by linear_combination h0
  have c1:a^2*(3*r*L+K)=0:=by linear_combination -2*(h1+h2-2*h0)
  have z0:r*L+K=0:=(mul_eq_zero.mp c0).resolve_left (pow_ne_zero 2 hr)
  have z1:3*r*L+K=0:=(mul_eq_zero.mp c1).resolve_left (pow_ne_zero 2 ha.ne')
  have e:r*L=0:=by linear_combination (z1-z0)/2
  have l0:L=0:=(mul_eq_zero.mp e).resolve_left hr
  exact ⟨l0,d0,by rw [l0,mul_zero,zero_add] at z0;exact z0⟩

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
