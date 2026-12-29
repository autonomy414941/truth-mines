import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sign of the locked radial potential, a test of the mixed term,
and the scalar rate comparison. No PDE or geometric inputs are formalized. -/
namespace RingCollar
noncomputable section

/-- The cancellation in the numerator after subtracting the horizon value. -/
theorem numerator (a y : ℝ) :
    (a^4*y^2 + 2*a^3*y + 4*a^2*y^2 - 4*a^2 - 2*a*y - y^2)
      - (5*a^2-1)*(y^2-1) = -(1-a^2)*(1+a*y)^2 := by
  ring

def den (a t : ℝ) : ℝ := (1-a*t)^2-a^2
def potential (a h t : ℝ) : ℝ := h*t^2/den a t
def rate (a h t : ℝ) : ℝ := 2*h*t*(1-a^2-a*t)/(den a t)^2

theorem den_deriv (a t : ℝ) :
    HasDerivAt (den a) (-2*a*(1-a*t)) t := by
  unfold den
  convert ((((hasDerivAt_id' t).const_mul a).const_sub 1).pow 2).sub_const
    (a^2) using 1
  ring

theorem potential_deriv (a h t : ℝ) (hd : den a t ≠ 0) :
    HasDerivAt (potential a h) (rate a h t) t := by
  unfold potential rate
  convert (((hasDerivAt_id' t).pow 2).const_mul h).div (den_deriv a t) hd using 1
  simp only [Pi.pow_apply]
  unfold den
  ring

theorem sign {a h t : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hh : 0 < h) (ht : 0 < t) (hy : a*t < 1-a) :
    0 < rate a h t ∧ HasDerivAt (potential a h) (rate a h t) t := by
  have h1 : 0 < 1-a^2-a*t := by nlinarith
  have hd : 0 < den a t := by
    unfold den
    nlinarith
  exact ⟨div_pos (by positivity) (by positivity), potential_deriv a h t hd.ne'⟩

theorem horizon {a h : ℝ} (ha : 0 < a) (ha1 : a < 1) (hh : 0 < h) :
    HasDerivAt (potential a h) 0 0 ∧
    HasDerivAt (rate a h) (2*h/(1-a^2)) 0 ∧ 0 < 2*h/(1-a^2) := by
  have hd : 0 < 1-a^2 := by nlinarith
  have ht : den a 0 = 1-a^2 := by unfold den; ring
  have hp : den a 0 ≠ 0 := by rw [ht]; exact hd.ne'
  refine ⟨?_,?_,by positivity⟩
  · simpa [rate] using potential_deriv a h 0 hp
  · unfold rate
    have u := (hasDerivAt_id' (0:ℝ)).const_mul (2*h)
    have v := ((hasDerivAt_id' (0:ℝ)).const_mul a).const_sub (1-a^2)
    convert (u.mul v).div ((den_deriv a 0).pow 2) (pow_ne_zero 2 hp) using 1
    simp only [Pi.pow_apply, Pi.mul_apply, ht]
    field_simp
    ring

/-- Outside the band a mixed product of opposite sign is absorbed. -/
theorem offBand {x n w b : ℝ} (hx : 0 ≤ x) (hn : 0 ≤ n) (hb : 0 < b)
    (out : 6*x ≤ b*w^2*n ∨ 6*n ≤ b*x) :
    3*x*n ≤ b*(x^2+w^2*n^2)/2 := by
  rcases out with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h hn, mul_nonneg hb.le (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right h hx, mul_nonneg hb.le (sq_nonneg (w*n))]

theorem rateGrowth {z c : ℝ} (hz : 0 ≤ z)
    (h : c ≤ z+4*z^3) : min 1 (c/5) ≤ z := by
  rcases le_total 1 z with h₁|h₁
  · exact (min_le_left _ _).trans h₁
  · have h₂ : z^2 ≤ 1 := by nlinarith
    have h₃ : z^3 ≤ z := by nlinarith [mul_le_mul_of_nonneg_left h₂ hz]
    exact (min_le_right _ _).trans (by linarith)

end
end RingCollar
