import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Thermal pressure comparison

Finite algebra for thermal.tex. The Gaussian integration, the
probabilistic estimates and the limiting arguments are on paper.
-/

set_option autoImplicit false
noncomputable section
namespace ThermalCircle

/-- Relative logarithmic cost of one twisted eigenphase, with
s the squared chord of that phase from 1. -/
theorem twist {q s : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hs : 0 ≤ s) (hs' : s ≤ 4) :
    q*s/4 ≤ Real.log (1+q*s/(1-q)^2)/2 := by
  have ha : 0 < 1-q := by linarith
  have hb : 0 ≤ q*s/(1-q)^2 := by positivity
  have hc : q*s + 2*(1-q)^2 ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hs' hq]
  calc
    _ ≤ q*s/(q*s+2*(1-q)^2) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    _ = 2*(q*s/(1-q)^2)/(q*s/(1-q)^2+2)/2 := by
      field_simp
    _ ≤ _ := by linarith [Real.le_log_one_add_of_nonneg hb]

/-- Cost per site after summing an exceptional set of seam faces. -/
theorem seam_average {T N R B : ℝ}
    (ht : 0 < T) (hn : 0 < N) :
    (N*T*R + N*(T*R))/(N*T*B) = 2*R/B := by
  by_cases hb : B = 0
  · simp [hb]
  field_simp
  ring

/-- Matching a cylinder upper bound with a lower bound.
Here z is the defect bounded off the retained event by M, and p is the
probability of its complement. -/
theorem defect {P U D z E T a p M : ℝ}
    (ht : 0 < T) (ha : 0 < a)
    (h₁ : U-E ≤ P) (h₂ : P ≤ U+E-D)
    (h₃ : a/T^4*(z-M*p) ≤ D) :
    z ≤ 2*E*T^4/a + M*p := by
  have h : a/T^4*(z-M*p) ≤ 2*E := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  rw [← sub_le_iff_le_add, le_div_iff₀ ha]
  linarith

/-- The two pressure errors in a normalized trace. -/
theorem heat_scale {x y z D E T : ℝ}
    (hx : |x-z-D| ≤ E) (hy : |y-z| ≤ E) :
    |T^4*(x-y)-T^4*D| ≤ 2*T^4*E := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ T^4 by positivity)]
  have h : |x-y-D| ≤ E+E := by
    rw [show x-y-D = (x-z-D)-(y-z) by ring]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ T^4 by positivity)]

/-- The entropy per spatial thermal volume is recovered from the
scaled energy and log partition function. -/
theorem entropy_scale (T V E Z : ℝ) :
    T^3/V*(Z+T*E) = T^3/V*Z + T^4/V*E := by ring

/-- A surviving separated covariance constrains a threshold test
that would force a transfer gap of c/u. -/
theorem trigger {c u t m Y : ℝ} (hu : 0 < u) (ht : 0 ≤ t)
    (hm : c/u ≤ m) (hc : m*t ≤ Y) : c*t ≤ Y*u := by
  have h := (mul_le_mul_of_nonneg_right hm ht).trans hc
  rwa [div_mul_eq_mul_div, div_le_iff₀ hu] at h

end ThermalCircle
