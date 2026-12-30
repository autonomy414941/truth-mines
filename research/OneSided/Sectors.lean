import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra for the critical two-torus argument. The cut estimates,
continued fraction theorems and differential equations are on paper. -/
namespace OneSided

/-- The two angular multipliers leave opposite signs of the mixed term. -/
theorem signed (t h n : ℝ) :
    -t * ((h + n)^2 - n^2) + 2 * (h + n) * h =
      (2 - t) * h^2 + 2 * (1 - t) * h * n := by ring

/-- The slowly capped common slope leaves a strictly positive mass. -/
theorem plateau {g r M l : ℝ} (h : (1 + 2 * M) * r ≤ g)
    (hr : 0 ≤ r) (hm : 0 ≤ M) :
    g * l^2 ≤ 2 * g * l^2 - M * r * l^2 := by
  have a : M * r ≤ g := by nlinarith [mul_nonneg hm hr]
  linarith [mul_le_mul_of_nonneg_right a (sq_nonneg l)]

/-- In the middle sector a loss forces a bounded normalized band. -/
theorem band {b B P y : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hp : 0 < P) (loss : b * y^2 + P / 2 - 2 * B * y < 0) :
    P / (4 * B) < y ∧ y < 2 * B / b ∧ P * b < 2 * B^2 := by
  have hy : P / (4 * B) < y := by
    rw [div_lt_iff₀ (by linarith : 0 < 4 * B)]
    linarith [mul_nonneg hb.le (sq_nonneg y)]
  have pos : 0 < y := lt_trans (div_pos hp (by linarith)) hy
  have small : y < 2 * B / b := by
    rw [lt_div_iff₀ hb]
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith
  refine ⟨hy, small, ?_⟩
  linarith [mul_neg_of_pos_of_neg hb loss, sq_nonneg (b * y - B)]

/-- The added slope pays for the adverse mixed term on its rising part. -/
theorem rise {r f g t : ℝ} (hr : 0 ≤ r) (hf : 18 * r ≤ f)
    (hg : f / 2 ≤ g) (ht : 0 ≤ t) (hs : t ≤ 1 / 8) :
    f / 4 ≤ -2 * (1 - t) * r + g - t * f := by
  have pos : 0 ≤ f := by linarith
  linarith [mul_nonneg ht hr, mul_le_mul_of_nonneg_right hs pos]

/-- Beyond the turnover a fixed part of the square is enough. -/
theorem fall {r f g t B : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ f)
    (hf : f ≤ 32 * r) (hg : -f ≤ g) (ht : 0 ≤ t) (hs : t ≤ 1 / 8)
    (hb : 160 * r ≤ B) :
    B / 2 + f ≤ B - 2 * (1 - t) * r + g - t * f := by
  linarith [mul_nonneg ht hr, mul_le_mul_of_nonneg_right hs hp]

/-- With the two independent bounds on each component of the source
the remaining exponent is at least 5/4 on the tail norm. -/
theorem source (Q a H C : ℝ) (ha : 24 * C ≤ a) (hh : 0 ≤ H) :
    C * H + (5 / 6) * (3 / 2 * Q) + (1 / 12) * (-(a * H) / 2) ≤
        5 / 4 * Q := by
  linarith [mul_le_mul_of_nonneg_right ha hh]

/-- The small-y correction can have a small supremum and still
pay the full linear error. -/
theorem small {z P B v l J : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hp : 16 * B ≤ P) (hb : 0 ≤ B) (hv : 1 ≤ v)
    (hj : 0 < J) (hl : J ≤ l) :
    B * (1 + v) ≤ l / (l + J) * (P * v / (1 + z)^2) := by
  have h : 0 < l + J := by linarith
  have h2 : 0 < (1 + z)^2 := by nlinarith
  have h3 : (1 + z)^2 ≤ 4 := by nlinarith
  have u : 1 / 2 ≤ l / (l + J) := by
    rw [le_div_iff₀ h]
    linarith
  have s : 4 * B * v ≤ P * v / (1 + z)^2 := by
    rw [le_div_iff₀ h2]
    have h4 : 0 ≤ 4 * B * v := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h3 h4,
      mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ v)]
  have pp : 0 ≤ 4 * B * v := by nlinarith
  have r := mul_le_mul u s pp (by linarith)
  nlinarith

/-- The side above an irrational number has positive product
when its rational approximation errors have the one-sided bound. -/
theorem above {p q a L : ℝ} (hq : 0 < q) (ha : 1 ≤ a) (hL : 0 < L)
    (err : 1 / 3 ≤ q * (p - a * q)) :
    L / 3 ≤ -(L * (-p + a * q)) * p := by
  have h : 0 < p - a * q := pos_of_mul_pos_right (by linarith) hq.le
  have hp : q ≤ p := by nlinarith
  have e : 1 / 3 ≤ (p - a * q) * p := by
    nlinarith [mul_le_mul_of_nonneg_right hp h.le]
  linarith [mul_le_mul_of_nonneg_left e hL.le]

end OneSided
