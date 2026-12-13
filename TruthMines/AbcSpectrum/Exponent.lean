import TruthMines.AbcSpectrum.Height

/-!
# Optimizing the height for a prescribed exponent increment

For reciprocal increment `x`, use log heights up to
`(d x / log x)²`. Charging the exponent increment against that entire
height costs `d²` units of `x / log² x`. The peak available budget after
this charge is the reciprocal of the height coefficient.
-/

open Filter Real

noncomputable section

namespace AbcSpectrum

/-- Scale of the lower bounds on both log count and log gain. -/
def unitSize (x : ℝ) : ℝ := x / log x ^ 2

/-- Log height at the top of the interval. -/
def top (d x : ℝ) : ℝ := (d * (x / log x))^2

lemma top_atTop {d : ℝ} (hd : 0 < d) : Tendsto (top d) atTop atTop := by
  have h := tendsto_size.const_mul_atTop hd
  unfold top
  simpa only [sq] using h.atTop_mul_atTop₀ h

private lemma balance {d x r : ℝ} (hd : 0 < d) (hx : 1 < x)
    (h₁ : 1 < top d x) (h₂ : d ≤ log x) (hr : 0 ≤ r) :
    (d^2 + r) * unitSize x ≤ (2 * (d^2 + r) / d) * (√(top d x) / log (top d x)) := by
  have hl := log_pos hx
  have hp := zero_lt_one.trans hx
  have hle : d * (x/log x) ≤ x := by rw [← mul_div_assoc,div_le_iff₀ hl]; nlinarith
  have hlog : log (top d x) ≤ 2 * log x := by
    refine le_trans (log_le_log (zero_lt_one.trans h₁)
      (pow_le_pow_left₀ (by positivity : 0 ≤ d*(x/log x)) hle 2)) ?_
    rw [log_pow]
    norm_num
  have he : √(top d x) = d * (x/log x) := sqrt_sq (by positivity)
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (log_pos h₁) hlog) (by positivity))
  unfold unitSize
  exact le_of_eq (by field_simp)

private lemma admissible_parameter {r : ℝ} (hr : 0 ≤ r) (hc : coefficient * r < 1) :
    ∃ d : ℝ, 0 < d ∧ coefficient * (2 * (d^2 + r) / d)^2 < 16 := by
  let d := √(1/coefficient)
  have hc' := coefficient_pos
  have hd : 0 < d := by unfold d; positivity
  have he : coefficient * d^2 = 1 := by
    unfold d
    rw [sq_sqrt (by positivity)]
    field_simp
  have hlt : 2 * (d^2 + r) / d < 4*d := by
    rw [div_lt_iff₀ hd]
    have := lt_of_mul_lt_mul_left (hc.trans_eq he.symm) hc'.le
    linarith
  refine ⟨d,hd,(mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hlt (by positivity) (by decide : (2:ℕ) ≠ 0)) hc').trans_eq ?_⟩
  linarith

/-- For reciprocal increment `x`, the interval stays the same for every split.
The entire possible cost of increasing the exponent has already been paid. -/
theorem exponent_count {r : ℝ} (hr : 0 ≤ r) (hc : coefficient * r < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x in atTop, ∀ {L U : ℝ}, 0 ≤ L → 0 ≤ U →
      L + U ≤ r * unitSize x →
      exp U < ((window (top d x / 2) (top d x) (L + x⁻¹ * top d x)).ncard : ℝ) := by
  obtain ⟨d,hd,h⟩ := admissible_parameter hr hc
  refine ⟨d,hd,?_⟩
  filter_upwards [(top_atTop hd).eventually (height_count (by positivity) h),
    (top_atTop hd).eventually (eventually_gt_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop d), eventually_gt_atTop 1]
    with x hH h₁ h₂ hx L U hL hU hLU
  have hp := zero_lt_one.trans hx
  have h₃ := zero_lt_one.trans h₁
  apply hH (by positivity) hU
  have he : x⁻¹ * top d x = d^2 * unitSize x := by
    unfold top unitSize
    field_simp
  exact le_trans (by linarith) (balance hd hx h₁ h₂ hr)

/-- Numerical lower bound for the available budget after the exponent charge. -/
theorem budget_287369 : coefficient * 2.87369 < 1 := by
  rw [coefficient, exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_lt_iff₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.89510) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

end AbcSpectrum
