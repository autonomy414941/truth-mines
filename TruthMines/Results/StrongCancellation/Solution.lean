module

public import TruthMines.Results.StrongCancellation.Statement
import TruthMines.Results.StrongCancellation.Average

/-!
# Proofs for Strongly Cancellative Sets on Products of Chains
-/

noncomputable section

namespace TruthMines.Results.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

private theorem loss (n : ℕ) (hn : 2 ≤ n) :
    2 * log ((n : ℝ) - 1) ≤ 2 * log n - 2 * log 2 / n := by
  have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < ((n : ℝ) - 1) / n from
    div_pos (by linarith) hn')
  rw [log_div (by linarith) hn'.ne', sub_div, div_self hn'.ne'] at hl
  have ht := div_le_div_of_nonneg_right
    (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]) hn'.le
  rw [mul_div_assoc]
  linarith only [hl, ht]

public theorem bound : Claim.bound := by
  intro I _ m C hm h hc
  exact ⟨(loss _ hc).trans (averaged hm h (card_pos.mp (by omega))),
    sum_le_sum fun i _ ↦ cost_upper (hm i)⟩

private theorem cost_formula {m : ℕ} (hm : 2 ≤ m) :
    2 * m * cost m = (m : ℝ) ^ 2 * log m - (m - 1 : ℝ) ^ 2 * log (m - 1 : ℝ) := by
  have hh : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have hu : 0 < (m : ℝ) - 1 := by linarith
  rw [cost, corrected, area, show 1 - 1 / (m : ℝ) = (m - 1 : ℝ) / m by field_simp]
  simp only [negMulLog_def, log_div one_ne_zero hp.ne', log_one, log_div hu.ne' hp.ne']
  field_simp
  ring

public theorem strong_bound : Claim.strong_bound := by
  intro m k hm C h
  by_cases hc : 2 ≤ C.card
  · have hh := (bound (m := fun _ : Fin k ↦ m) (fun _ ↦ hm) h hc).1
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    have hu : 0 < m - 1 := by omega
    have hv : 0 < C.card - 1 := by omega
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    push_cast [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 1 ≤ C.card by omega)]
    have he := congrArg (fun z : ℝ ↦ k * z) (cost_formula hm)
    linarith only [he, mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * (m : ℝ) by positivity)]
  rw [show C.card - 1 = 0 by omega, zero_pow (show 4 * m ≠ 0 by omega), zero_mul]
  exact Nat.zero_le _

end TruthMines.Results.StrongCancellation

end
