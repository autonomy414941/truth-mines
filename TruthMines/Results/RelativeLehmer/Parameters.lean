module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt

/-!
# Choosing the number of powers

Use m = 4 + ceil(sqrt(3 log n / log p)). After normalization by
the number of points, the p-adic gain exceeds the cost by at least 2/3.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Real Finset

lemma log_small {x : ℝ} (hx : 0 < x) :
    log x ≤ 7/5 + x/4 - 1 := by
  have H := log_le_sub_one_of_pos (show 0 < x/4 by positivity)
  have he : log 4 = 2*log 2 := by
    simpa only [show (2:ℝ)^2=4 by norm_num,Nat.cast_ofNat] using log_pow (2:ℝ) 2
  rw [log_div hx.ne' (by norm_num),he] at H
  linarith [log_two_lt_d9]

private lemma cover {p n m t : ℝ} (hp : 2 ≤ p) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (ht' : t^2 * log p = 3*log n) (hm : t + 4 ≤ m) :
    2/3 ≤ (m^2-1)/3 * log p - 1 - log (n*m+1) := by
  have hl : 69/100 ≤ log p := by
    linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ)<2) hp]
  have hm0 : 0 ≤ m := by linarith
  have h1 := log_le_log (show 0 < n*m+1 by nlinarith) (show n*m+1 ≤ n*(m+1) by linarith)
  rw [log_mul (by linarith) (by linarith)] at h1
  have h2 := log_small (show 0 < m+1 by linarith)
  have h3 : 8*m - 17 ≤ m^2 - 1 - t^2 := by nlinarith [sq_nonneg (m-t-4)]
  have h4 := mul_le_mul h3 hl (by norm_num) (by nlinarith)
  linarith

lemma geometric {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ i ∈ range (m+1), p^i ≤ 2*p^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (pow_nonneg (by linarith : 0 ≤ p) m)]

theorem choose_layers {p n : ℝ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ 2/3 ≤ ((m:ℝ)^2-1)/3 * log p - 1 - log (n*m+1) ∧
      ∑ i ∈ range m, p^i ≤ 2*p^4 * exp (√(3*log p*log n)) := by
  have hp0 : 0 < p := by linarith
  have hl := log_pos (show 1 < p by linarith)
  let t := √(3*log n/log p)
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht' : t^2 * log p = 3 * log n := by
    unfold t
    rw [sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (log_nonneg hn)) hl.le),
      div_mul_cancel₀ _ hl.ne']
  have hs : √(3*log p*log n) = t*log p := by
    rw [← sqrt_sq (show 0 ≤ t*log p from mul_nonneg ht hl.le)]
    congr 1
    linear_combination -(log p)*ht'
  let a := ⌈t⌉₊
  have ha : t ≤ (a:ℝ) := Nat.le_ceil t
  have ha' : (a:ℝ) < t+1 := Nat.ceil_lt_add_one ht
  refine ⟨a+3+1,by omega,cover hp hn ht ht' (by push_cast; linarith),?_⟩
  apply (geometric hp (a+3)).trans
  have hpow : p^(a+3) ≤ p^4 * exp (√(3*log p*log n)) := by
    rw [hs,← exp_log hp0,← exp_nat_mul,← exp_nat_mul,log_exp,← exp_add]
    apply exp_le_exp.mpr
    push_cast
    nlinarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow (by norm_num)

end TruthMines.Results.RelativeLehmer
