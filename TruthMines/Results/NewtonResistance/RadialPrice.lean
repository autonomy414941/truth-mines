module

public import TruthMines.Results.NewtonResistance.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-dimensional dual estimate. Price a unit of radial drop at half
the radius 1−L. The positive excess price is confined to the rim and is
quadratically accurate there. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.NewtonResistance

/-- Height parametrized by the width of the reference rim. -/
def height (L : ℝ) := L + L ^ 2 / 2

def price (L d : ℝ) := d / 2 + d ^ 2 / 4 + 2 * L ^ 3

def rim (L : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  if 1 - L < r then f (r - (1 - L)) else 0

variable {L p r d : ℝ}

theorem gain_le_half (hp : 0 ≤ p) : gain p ≤ p / 2 := by
  rw [gain, div_le_iff₀ (by positivity : 0 < 1 + p ^ 2)]
  linarith [mul_nonneg hp (sq_nonneg (p - 1))]

private theorem large_slope_penalty (hp : 1 ≤ p) :
    gain p ≤ p / 2 - (p - 1) ^ 2 / (4 * p) := by
  have hp' : 0 < p := by linarith
  unfold gain
  field_simp
  linarith [mul_nonneg (sq_nonneg (p - 1)) (show 0 ≤ p ^ 2 - 1 by nlinarith)]

private theorem price_bound (hL : 0 ≤ L) (hL' : L ≤ 1 / 100) (hr : 1 - L ≤ r)
    (hd : 0 ≤ d) (hd' : d ≤ L) (hp : 1 ≤ p) :
    d * p / 2 - r * ((p - 1) ^ 2 / (4 * p)) ≤ price L d := by
  have hp' : 0 < p := by linarith
  unfold price
  rcases le_total (1 + 4 * L) p with hb | hb
  · have he : 2 * d * p ≤ r * (p - 1) := by
      have h := mul_nonneg (show 0 ≤ 1 - 3 * L by linarith)
        (show 0 ≤ p - 1 - 4 * L by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hd' hp'.le,
        mul_le_mul_of_nonneg_right hr (show 0 ≤ p - 1 by linarith)]
    have hh : d * p / 2 - r * ((p - 1) ^ 2 / (4 * p)) ≤ d / 2 := by
      field_simp
      linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ p - 1 by linarith)]
    linarith [sq_nonneg d, show 0 ≤ L ^ 3 by positivity]
  · have hr' : 0 < r := by linarith
    have hh : d * p / 2 - r * ((p - 1) ^ 2 / (4 * p)) ≤
        d / 2 + p * d ^ 2 / (4 * r) := by
      field_simp
      linarith [sq_nonneg (r * (p - 1) - p * d)]
    have he : p ≤ (1 + 6 * L) * r := by
      nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + 6 * L by positivity)]
    have ht : p * d ^ 2 / (4 * r) ≤ (1 + 6 * L) * d ^ 2 / 4 := by
      field_simp
      linarith [mul_le_mul_of_nonneg_right he (sq_nonneg d)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 2) hL,
      show 0 ≤ L ^ 3 by positivity]

theorem priced_gain (hL : 0 ≤ L) (hL' : L ≤ 1 / 100) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hp : 0 ≤ p) : r * gain p ≤ (1 - L) / 2 * p + rim L (price L) r := by
  unfold rim
  split
  next h =>
    let d := r - (1 - L)
    have hd : 0 ≤ d := sub_nonneg.mpr h.le
    have hd' : d ≤ L := by unfold d; linarith
    rcases le_total p 1 with hp' | hp'
    · unfold price
      linarith [mul_le_mul_of_nonneg_left (gain_le_half hp) hr,
        mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr h.le), sq_nonneg (r - (1 - L)),
        show 0 ≤ L ^ 3 by positivity]
    · have hq := price_bound hL hL' h.le hd hd' hp'
      unfold d at hq
      linarith [mul_le_mul_of_nonneg_left (large_slope_penalty hp') hr]
  next h =>
    linarith [mul_le_mul_of_nonneg_left (gain_le_half hp) hr,
      mul_le_mul_of_nonneg_right (le_of_not_gt h) hp]

end TruthMines.Results.NewtonResistance
