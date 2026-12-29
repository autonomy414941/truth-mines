module

public import TruthMines.Results.BinarySidon.Statement
import TruthMines.Results.BinarySidon.Packing
import TruthMines.Core.Analysis.PolynomialExponentialDecay

/-!
# An upper bound of 0.5747235 on the binary Sidon rate
-/

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Filter

private def limitSize (n : ℕ) : ℝ := exp (0.5747235 * n * log 2)

private theorem diagonal_small :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^n * diagBound n ≤ 0.000000009 * limitSize n := by
  have ha : 0 < 0.00000004 * log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  filter_upwards [Core.Analysis.eventually_pow_add_one_mul_exp_neg_le 4 ha (by norm_num : (0:ℝ) < 0.000000009)] with n hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hn (exp_pos _).le)
  rw [two_pow, diagBound, limitSize, mul_left_comm (exp _), mul_assoc _ (exp _) (exp _), ← exp_add, ← exp_add]
  congr 2
  ring

private theorem near_small :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^n * nearBound n ≤ 0.000000009 * limitSize n ^ 2 := by
  have ha : 0 < 0.00000002 * log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  filter_upwards [Core.Analysis.eventually_pow_add_one_mul_exp_neg_le 0 ha (by norm_num : (0:ℝ) < 0.000000009)] with n hn
  rw [pow_zero, one_mul] at hn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  rw [two_pow, nearBound, limitSize, sq, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

private theorem solve_bound {n : ℕ} {M : ℝ}
    (h : 0.00000002 * M ^ 2 ≤ (2:ℝ)^n * (M * diagBound n + nearBound n))
    (hd : (2:ℝ)^n * diagBound n ≤ 0.000000009 * limitSize n)
    (he : (2:ℝ)^n * nearBound n ≤ 0.000000009 * limitSize n ^ 2) :
    M ≤ limitSize n := by
  by_contra! hM
  have hp : 0 < limitSize n := exp_pos _
  have hm := hp.trans hM
  have h1 := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hM.le
    (by norm_num : (0:ℝ) ≤ 0.000000009))) hm.le
  have h2 := he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hM.le 2)
    (by norm_num : (0:ℝ) ≤ 0.000000009))
  linarith [sq_pos_of_pos hm]

/-- Every sufficiently long binary Sidon code has size at most
2^(0.5747235 n). The threshold is uniform over all codes and all weights. -/
public theorem binary_sidon_bound : Claim.binary_sidon_bound := by
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop 0, eventually_witness, diagonal_small, near_small]
    with n hn h hd he
  obtain ⟨X, ρ, hw⟩ := h
  exact fun C hc ↦ solve_bound (hw.packing hn hc) hd he

end TruthMines.Results.BinarySidon
