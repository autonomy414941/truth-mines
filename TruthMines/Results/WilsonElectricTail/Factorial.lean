module

public import TruthMines.Results.WilsonElectricTail.Ratio

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

open Real

theorem log_factorial (n : ℕ) (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / (n+1) by positivity)
    rw [Real.log_div hp.ne' (by positivity)] at h
    have e := mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)+1 by positivity)
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (show (n:ℝ)+1 ≠ 0 by positivity)] at e
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Nat.cast_add, Nat.cast_one]
    linarith

theorem lower_log {b : ℝ} (hb : 0 < b) (n : ℕ) (hn : 1 ≤ n) :
    2*(n : ℝ)*(1+log b - log n) - (70*b+b^2/4+2+16*log ((n:ℝ)+1)) ≤
      log (lowerSize b n) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold lowerSize
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow, log_div (by positivity)
    (by positivity), log_div (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  linarith [log_factorial n hn, log_le_log hp (show (n:ℝ) ≤ n+1 by linarith)]

theorem price_log {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    log (price b r) = log (b*r/2 + 1) + b*r/2 := by
  unfold price
  rw [log_mul (by positivity) (by positivity), log_exp]

theorem upper_log {b : ℝ} (hb : 0 < b) (n : ℕ) (hn : 1 ≤ n) :
    log (exp (72*b) * upperSize b (n/b) n) ≤
      2*(n : ℝ)*(1+log b - log n) + (72*b + 12*√(b*n) + 10*log ((n:ℝ)+1)) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < (n : ℝ)/b := by positivity
  have hs : b*√((n:ℝ)/b) = √(b*n) := by
    conv_lhs => lhs; rw [← sqrt_sq hb.le]
    rw [← sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  have he : b/2*((n:ℝ)/b)/2 = (n:ℝ)/4 := by field_simp; norm_num
  unfold upperSize totalPrice
  rw [log_mul (by positivity) (by unfold price; positivity), log_exp,
    log_mul (by positivity) (by unfold price; positivity), log_pow,
    log_div (by positivity) (by positivity), log_pow, log_div hp.ne' hb.ne', log_pow,
    log_mul (by unfold price; positivity) (by unfold price; positivity), log_pow, log_pow,
    price_log (half_pos hb) hr, price_log hb (by positivity), hs, he]
  push_cast
  have h1 := log_le_log (show 0 < (n:ℝ)/4+1 by positivity)
    (show (n:ℝ)/4+1 ≤ n+1 by linarith)
  have h2 := log_le_sub_one_of_pos (show 0 < √(b*n)/2+1 by positivity)
  linarith

end TruthMines.Results.WilsonElectricTail
