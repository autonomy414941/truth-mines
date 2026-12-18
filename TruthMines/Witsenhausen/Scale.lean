module

public import TruthMines.Witsenhausen.Problem

/-!
# Balancing the spacing with the price of first-stage displacement

Write s = log(1/a) for the logarithm of the inverse first-stage weight.
The spacing below solves D²/8 = s + (log s)/2. This gives
D exp(−D²/8) between a and 4a.
-/

@[expose] public section

noncomputable section

open Real

namespace TruthMines.Witsenhausen

def spacing (s : ℝ) : ℝ := √(8*s + 4*log s)

lemma spacing_sq {s : ℝ} (hs : 2 ≤ s) : (spacing s)^2 = 8*s + 4*log s := by
  apply sq_sqrt
  linarith [log_nonneg (show 1 ≤ s by linarith)]

lemma spacing_bounds {s : ℝ} (hs : 2 ≤ s) :
    4 ≤ spacing s ∧ (spacing s)^2 ≤ 12*s := by
  have hp : 0 < s := by linarith
  constructor
  · apply le_sqrt_of_sq_le
    linarith [log_nonneg (show 1 ≤ s by linarith)]
  · rw [spacing_sq hs]
    linarith [log_le_sub_one_of_pos hp]

lemma balance {a s : ℝ} (ha : 0 < a) (hs : 2 ≤ s) (he : s = log (1/a)) :
    a ≤ spacing s * exp (-((spacing s)^2) / 8) ∧
      spacing s * exp (-((spacing s)^2) / 8) ≤ 4*a := by
  have hp : 0 < s := by linarith
  have hx : exp (-((spacing s)^2) / 8) = a / √s := by
    rw [spacing_sq hs, show -(8*s + 4*log s)/8 = -(s + log s * (1/2)) by ring,
      exp_neg, exp_add, exp_mul, ← sqrt_eq_rpow, exp_log hp, he, exp_log (by positivity)]
    field_simp
  have hl : √s ≤ spacing s := by
    apply sqrt_le_sqrt
    linarith [log_nonneg (show 1 ≤ s by linarith)]
  have hu : spacing s ≤ 4 * √s := by
    have h := (spacing_bounds hs).2
    have ht : (4 * √s)^2 = 16*s := by rw [mul_pow, sq_sqrt hp.le]; ring
    nlinarith [sqrt_nonneg s]
  rw [hx, ← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ (by positivity), mul_comm a]
    exact mul_le_mul_of_nonneg_right hl ha.le
  · rw [div_le_iff₀ (by positivity), mul_right_comm (4 : ℝ) a]
    exact mul_le_mul_of_nonneg_right hu ha.le

private lemma exp_cubic {s : ℝ} (hs : 0 ≤ s) : s^3 ≤ 3 * exp s := by
  have h1 : 9/4 ≤ exp 1 := by
    rw [show (1 : ℝ) = 1/2 + 1/2 by norm_num, exp_add]
    nlinarith [add_one_le_exp (1/2)]
  have hl : s ≤ 4/3 * exp (s/3) := by
    have h : 9/4 * (s/3) ≤ exp 1 * exp (s/3 - 1) :=
      mul_le_mul h1 (by linarith [add_one_le_exp (s/3 - 1)]) (by positivity) (exp_pos _).le
    rw [← exp_add, show (1 : ℝ) + (s/3 - 1) = s/3 by ring] at h
    linarith
  have h := pow_le_pow_left₀ hs hl 3
  rw [mul_pow, ← exp_nat_mul] at h
  norm_num at h
  rw [show 3 * (s/3) = s by ring] at h
  linarith [exp_pos s]

lemma boundary {a s σ : ℝ} (ha : 0 < a) (hs : 2 ≤ s) (he : s = log (1/a)) (hσ : 0 < σ)
    (hj : 1 ≤ a*σ^2) : (spacing s)^3 / (12*σ) ≤ 6 := by
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) (spacing_bounds hs).2 3
  have h₂ : s^3 ≤ 3 * σ^2 := by
    have h : exp s ≤ σ^2 := by
      rw [he, exp_log (by positivity), div_le_iff₀ ha, mul_comm]
      exact hj
    exact (exp_cubic (by linarith)).trans (by linarith)
  have h₃ : ((spacing s)^3)^2 ≤ (6 * (12*σ))^2 := by linarith only [h₁, h₂]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end TruthMines.Witsenhausen
