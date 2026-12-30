import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebraic steps in the critical angular and radial estimates.
No reduction of the Einstein equations or spectral convergence is
formalized by this file. -/
namespace CriticalSpin

/-- The matrix equation excludes two double roots as well as one
fourth-order root. The hypotheses use positivity at the midpoint and
positivity of the endpoint averages. -/
theorem noPair {a b c d e f r : ℝ}
    (h : 0 < a*d) (hc : 0 < c) (hf : 0 < f)
    (hu : 0 < a*r^2 + c) (hw : 0 < d*r^2 + f)
    (ode : 2*(a*f + c*d) - b*e = 1)
    (coeff : a*f + b*e + c*d + 1 = -2*a*d*r^2) : False := by
  have g : 0 ≤ a*d*r^2 := mul_nonneg h.le (sq_nonneg r)
  rcases (mul_pos_iff.mp h) with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · linarith [mul_pos h1 hf, mul_pos hc h2]
  · linarith [mul_neg_of_neg_of_pos h1 hw, mul_neg_of_neg_of_pos h2 hu]

/-- The scalar and tensor rates in a common normalization. -/
theorem spin {d u v h R s : ℝ} (osc : 2*d^2=u*v)
    (cut : u*v=h-1+4*u*R) (rotation : s=4*u*R+h-1) : s=2*d^2 := by
  linarith

/-- Strict positivity where the arithmetic product exceeds the
limiting threshold. -/
theorem angular {p a b y : ℝ} (hb : 0 < b) (above : a^2 / (8*b) < p) :
    0 < 2*p - a*y + b*y^2 := by
  rw [div_lt_iff₀ (by linarith : 0 < 8*b)] at above
  have h : 0 < 4*b*(2*p - a*y + b*y^2) := by
    linarith [sq_nonneg (2*b*y-a)]
  exact pos_of_mul_pos_right h (by linarith)

/-- The lower bound for the integrated slope on the first interval.
Here x is the square root of the normalized angular argument. -/
theorem phaseLeft {r : ℝ} (hr : r^2=2) (hp : 0 < r) (x : ℝ) :
    13/20 < 1 - (4 - 2*r)*x + x^2 := by
  have h : 113/80 < r := by
    by_contra! a
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 113/80 + r by linarith)]
  linarith [sq_nonneg (x - (2-r))]

/-- On the second interval x² equals twice the normalized argument. -/
theorem phaseRight {x : ℝ} (hp : 0 ≤ x) (hl : 2 ≤ x^2)
    (hr : x ≤ 2) : 13/20 < 2*x - x^2/2 - 1 := by
  have h : 7/5 ≤ x := by
    by_contra! a
    nlinarith [mul_pos (sub_pos.mpr a) (show 0 < 7/5 + x by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]

theorem allowance :
    (99/101 : ℝ)*(99/100)*(13/20) > 3/5 + 1/100 := by norm_num

/-- With a normalized slope cost at most 2/5 the improved weight
beats the old exponent and the source stays integrable. -/
theorem improve {a : ℝ} (ha : 0 < a) :
    a < (3/5)*(9*a/5) ∧ 2*(9*a/5) - 2*a*(19/10) = -a/5 := by
  constructor <;> linarith

/-- A radial oscillator still pays for the excess below threshold. -/
theorem endpoint {y d g : ℝ} (hy : 0 < y) (h : g < y/2*d) :
    0 < d - 2*g/y := by
  have r : 2*g/y < d := by
    rw [div_lt_iff₀ hy]
    linarith
  linarith

/-- The arithmetic threshold in the chosen critical string. -/
theorem string {d r : ℝ} (hd : d^2 = 3/2) (hr : r^2 = 2) :
    ((2*r-1)*d)^2 / (8*(1/2)) = 3/8*(9-4*r) := by
  rw [mul_pow, hd]
  linarith

/-- The upper approximations in the quadratic irrational example use
a positive integer of at least three. -/
theorem productBound {p q L : ℝ} (hp : 0 < p) (hL : 0 < L)
    (order : q < p) (gap : 3 ≤ 3*p^2-3*q^2) :
    L/2 ≤ L*p*(p-q) := by
  have g : 1/2 ≤ p*(p-q) := by
    nlinarith [sq_nonneg (p-q)]
  have z : 0 < L*p := mul_pos hL hp
  have a : 0 < L*p*(p-q) := mul_pos z (sub_pos.mpr order)
  linarith [mul_le_mul_of_nonneg_left g hL.le]

end CriticalSpin
