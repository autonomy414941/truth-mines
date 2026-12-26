module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Displacement cost of a frequency ball

The midpoint of a chord of length `2 √(1 − t²)` in the unit ball has norm at most
`t`. Enlarging the midpoint set to that entire ball leaves a radial second moment.
Its volume factor `t^d` must counterbalance a quadratic in the dimension.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

private lemma exp_four {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y^2/2 + y^3/6 + y^4/24 ≤ Real.exp y := by
  convert Real.sum_le_exp_of_nonneg hy 5 using 1
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma quartic {y : ℝ} (hy : 0 ≤ y) : 0 ≤ y^4 + 4*y^3 - 12*y^2 + 12 := by
  rcases le_total y 1 with h | h
  · have h2 := pow_le_pow_left₀ hy h 2
    linarith [show 0 ≤ y^3 by positivity, show 0 ≤ y^4 by positivity]
  · have hz : 0 ≤ y - 1 := sub_nonneg.mpr h
    rw [show y^4 + 4*y^3 - 12*y^2 + 12 =
      (y-1)^4 + 8*(y-1)^3 + (2*(y-1)-2)^2 + 2*(y-1)^2 + 1 by ring]
    positivity

private lemma price_poly {d y : ℝ} (hd : 1 ≤ d) (hy : 0 ≤ y) :
    (d+2)^2*y^2 + (d+2)*y*(d-y) + (d+2)/(2*(d+4))*(d-y)^2 ≤
      Real.exp y * (d+y)^2 := by
  have hd0 : 0 < d := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_four hy) (sq_nonneg (d+y)))
  have ha := sub_nonneg.mpr hd
  have h₀ : 0 ≤ 5*y^6+30*y^5+105*y^4+260*y^3-336*y^2+72*y+84 := by
    rw [show 5*y^6+30*y^5+105*y^4+260*y^3-336*y^2+72*y+84 =
      y*(16*y-8)^2+(10*y^2-9)^2+5*y^6+30*y^5+5*y^4+4*y^3+100*y^2+8*y+3 by ring]
    positivity
  have h₁ : 0 ≤ y^6+16*y^5+71*y^4+212*y^3-312*y^2+96*y+180 := by
    rw [show y^6+16*y^5+71*y^4+212*y^3-312*y^2+96*y+180 =
      y*(14*y-9)^2+(8*y^2-9)^2+y^6+16*y^5+7*y^4+16*y^3+84*y^2+15*y+99 by ring]
    positivity
  have h₂ : 0 ≤ 2*y^5+15*y^4+52*y^3-108*y^2+24*y+108 := by
    rw [show 2*y^5+15*y^4+52*y^3-108*y^2+24*y+108 =
      y*(7*y-4)^2+(3*y^2-9)^2+2*y^5+6*y^4+3*y^3+2*y^2+8*y+27 by ring]
    positivity
  apply (mul_le_mul_iff_right₀ (show 0 < 24*(d+4) by positivity)).mp
  have he : 24*(d+4)*((d+2)^2*y^2 + (d+2)*y*(d-y) + (d+2)/(2*(d+4))*(d-y)^2) =
      24*(d+4)*((d+2)^2*y^2 + (d+2)*y*(d-y)) + 12*(d+2)*(d-y)^2 := by
    field_simp
    ring
  rw [he]
  linarith only [h₀, mul_nonneg ha h₁, mul_nonneg (sq_nonneg (d-1)) h₂,
    mul_nonneg (pow_nonneg ha 3) (quartic hy)]

private lemma radius_decay {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (d : ℕ) :
    t^d * Real.exp ((d:ℝ) * ((1-t^2)/(1+t^2))) ≤ 1 := by
  have h : 0 ≤ (1-t^2)/(1+t^2) := div_nonneg (by nlinarith) (by positivity)
  have h' : (1-t^2)/(1+t^2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hu := Real.sum_range_le_log_div h h' 1
  rw [show (1+(1-t^2)/(1+t^2))/(1-(1-t^2)/(1+t^2)) = (t^2)⁻¹ by
        field_simp
        ring, Real.log_inv, Real.log_pow] at hu
  norm_num at hu
  rw [← Real.exp_log (pow_pos ht d), ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
  rw [← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (by linarith)

theorem radius_price {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t^d * (4*(1-t^2)^2 + 8*(1-t^2)*t^2/((d:ℝ)+2) +
      8*t^4/(((d:ℝ)+2)*(d+4))) ≤ 4*(2/((d:ℝ)+2))^2 := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  let y := (d:ℝ) * ((1-t^2)/(1+t^2))
  have hy : 0 ≤ y := mul_nonneg hd0.le (div_nonneg (by nlinarith) (by positivity))
  let a := (d:ℝ)
  have ha : 0 < a := hd0
  have he : 4*(1-t^2)^2 + 8*(1-t^2)*t^2/(a+2) + 8*t^4/((a+2)*(a+4)) =
      ((a+2)^2*y^2 + (a+2)*y*(a-y) + (a+2)/(2*(a+4))*(a-y)^2) *
      (4*(2/(a+2))^2/(a+y)^2) := by
    have hu : (1-t^2)*(a+y) = 2*y := by
      change (1-t^2)*(a+a*((1-t^2)/(1+t^2))) = 2*(a*((1-t^2)/(1+t^2)))
      field_simp
      ring
    have hv : t^2*(a+y) = a-y := by linarith
    have hp : a+y ≠ 0 := by positivity
    rw [show t^4 = (t^2)^2 by ring, (eq_div_iff hp).mpr hu,
        (eq_div_iff hp).mpr hv]
    field_simp
    ring
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (price_poly hd1 hy) (show 0 ≤ 4*(2/(a+2))^2/(a+y)^2 by positivity)) (pow_pos ht d).le) ?_
  have h := mul_le_mul_of_nonneg_right (radius_decay ht ht1 d)
    (show 0 ≤ 4*(2/(a+2))^2 by positivity)
  change t^d * (Real.exp y * (a+y)^2 * _) ≤ 4*(2/(a+2))^2
  convert h using 1
  · change _ = t^d * Real.exp y * _
    field_simp
  · ring

end TruthMines.Results.NeumannCount
