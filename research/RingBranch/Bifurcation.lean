import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Exact signs in the comparison family and auxiliary implications of bifurcation. -/
namespace RingBranch

def rod (s u n : ℝ) : ℝ :=
  s^5*u + (9*u^2-8*n)*s^4 + (11*u^3-8*n*u)*s^3 + (3*u^4-16*n*u^2)*s^2 +
  (24*s*u^3+8*u^4)*n - 128*n^2*u*(2*s+u)

theorem chord (s u n : ℝ) :
    s^2 * rod s u n =
      (s^2-4*n)*(s^5*u+9*s^4*u^2+11*s^3*u^3+3*s^2*u^4) +
      4*n*s^2*(u^2-s^2)*(2*s^2+17*s*u+5*u^2) +
      32*u*(2*s+u)*n*(s^2-4*n)*s^2 := by
  unfold rod
  ring

theorem rodPositive {a b : ℝ} (hb : 0 < b) (h : b < a) (ha : a < 1) :
    0 < rod (a+b) (1+a*b) (a*b) := by
  have hp := lt_trans hb h
  have h₁ : 0 < (a+b)^2-4*(a*b) := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr h)]
  have h₂ : 0 < (1+a*b)^2-(a+b)^2 := by
    have e : 0 < 1+a*b-(a+b) := by
      nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr (lt_trans h ha))]
    nlinarith [mul_pos e (show 0 < 1+a*b+(a+b) by positivity)]
  have hr : 0 < (a+b)^2 * rod (a+b) (1+a*b) (a*b) := by
    rw [chord]
    positivity
  exact pos_of_mul_pos_right hr (sq_nonneg _)

theorem rodDenominator {a b : ℝ} (hb : 0 < b) (h : b < a) (ha : a < 1) :
    0 < a^2*b^2+a^2*b+a*b^2-6*a*b+a+b+1 := by
  have hp := lt_trans hb h
  have e : 0 < (1-a)*(1-b) := mul_pos (sub_pos.mpr ha) (sub_pos.mpr (lt_trans h ha))
  have f : 0 < 1+a*b+2*(a+b) := by positivity
  nlinarith [mul_pos e f, sq_nonneg (a-b)]

theorem intensities {a b : ℝ} (hb : 0 < b) (h : b < a) :
    0 < a^4*b+a^3*b^2+a^3-6*a^2*b+a*b^2+a+b := by
  have hp := lt_trans hb h
  have e : a^4*b+a^3*b^2+a^3-6*a^2*b+a*b^2+a+b =
      b*(1-a^2)^2+a*(1-a*b)^2+a*(a-b)^2 := by ring
  rw [e]
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hp (sq_pos_of_pos (sub_pos.mpr h)))

theorem cone {a b : ℝ} (hb : 0 < b) (h : b < a) (ha : a < 1) :
    -2*(a+b)*(a^2+1)^2*(1-a*b)/(a*(1-a^2)^2*(1-b^2)) < 0 := by
  have hp := lt_trans hb h
  have h₁ : 0 < 1-a*b := by nlinarith
  have h₂ : 0 < 1-a^2 := by nlinarith
  have h₃ : 0 < 1-b^2 := by nlinarith
  rw [neg_mul, neg_mul, neg_mul, neg_div]
  exact neg_neg_of_pos (by positivity)

theorem normal {u v s t : ℝ} (h : 0 < s^2+t^2)
    (x : s*u-t*v = 0) (y : t*u+s*v = 0) : u = 0 ∧ v = 0 := by
  have a : (s^2+t^2)*u = 0 := by
    linear_combination s*x+t*y
  have b : (s^2+t^2)*v = 0 := by
    linear_combination -t*x+s*y
  exact ⟨(mul_eq_zero.mp a).resolve_left h.ne', (mul_eq_zero.mp b).resolve_left h.ne'⟩

theorem jetGap {σ c e y : ℝ} (hs : 0 < σ) (h : σ*y ≤ c*e) :
    y ≤ c*e/σ := (le_div_iff₀ hs).mpr (by rwa [mul_comm])

theorem transverse {a b v : ℝ} (ha : a < 0) (h : a*v+b=0)
    (r : a*v-b=0) : v = 0 := by
  have e : a*v=0 := by linarith
  exact (mul_eq_zero.mp e).resolve_left ha.ne

end RingBranch
