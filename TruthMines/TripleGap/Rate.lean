module

public import TruthMines.TripleGap.Converse
public import TruthMines.BinarySidon.Typical

/-!
# An upper rate strictly below one half for binary three-defective designs
-/

@[expose] public section

noncomputable section

namespace TruthMines.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

open Filter

theorem cost_bound {b n : ℕ} (h : b ≤ n) :
    factorCost b ≤ factorCost 1 * ((n:ℝ)+1)^2 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hs : 0 ≤ log 3 * beta := mul_nonneg (log_nonneg (by norm_num)) beta_pos.le
  have hp : penalty b ≤ penalty 1 * ((n:ℝ)+1) := by
    have hc : (b:ℝ) ≤ n := by exact_mod_cast h
    unfold penalty
    push_cast
    linarith [mul_le_mul_of_nonneg_left hc hs]
  have hl := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1:ℝ) ≤ n+1) (n := 2))
    (labels_nonneg 2)
  have he := pow_le_pow_left₀ (penalty_pos b).le hp 2
  unfold factorCost
  linarith

/-- Distinguishing all three-element subsets by their ordinary coordinate sums
forces an asymptotic rate at most 0.49950921 bits per coordinate. -/
theorem triple_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests 3 f → (Fintype.card A : ℝ) ≤ exp (n * (0.49950921 * log 2)) := by
  let K := L * factorCost 1
  have hk : 0 < K := mul_pos L_pos (cost_pos _)
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay 2 (mul_pos (by norm_num : (0:ℝ) < 2)
    (sub_pos.mpr slack)) (inv_pos.mpr hk)] with n hn
  intro A _ f hf
  by_cases hm : (Fintype.card A : ℝ) ≤ exp (n*exponent)
  · exact hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left slack.le (Nat.cast_nonneg _)))
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
    inv_mul_eq_div, le_div_iff₀ hk, mul_comm] at hn
  obtain ⟨a,b,he,hb,hc⟩ := lengths n
  have hi : (Fintype.card A : ℝ)^2 ≤ (8/3:ℝ)^n / L^b * factorCost b := by
    subst n
    exact count_bound hf ((exp_le_exp.mpr hb).trans (lt_of_not_ge hm).le)
  have hl : L * factorCost b ≤ K * ((n:ℝ)+1)^2 := by
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_bound (show b ≤ n by omega)) L_pos.le
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
  refine hi.trans ((mul_le_mul_of_nonneg_right hc (cost_pos _).le).trans ?_)
  rw [mul_right_comm L]
  refine (mul_le_mul_of_nonneg_right (hl.trans hn) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  push_cast
  congr 1
  ring

end TruthMines.TripleGap
