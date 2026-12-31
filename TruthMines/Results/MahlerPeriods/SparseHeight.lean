module

public import TruthMines.Results.MahlerPeriods.OrbitHeights

/-!
# Height control of arbitrary partial sums along an orbit

The sum of the exponent bounds up to stage k is at most q^k.
An arbitrary subset of stages may be omitted.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.Combinatorics.Words (along)

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence Finset

theorem OrbitBound.partial_sums {q : ℕ} (hq : 1 < q) {u : ℕ → qbar} (h : OrbitBound q u)
    (A : Set ℕ) :
    OrbitBound q (fun k => ∑ n ∈ range k, A.indicator u n) := by
  obtain ⟨H, hH, hu⟩ := h.bound
  obtain ⟨S, hS, hm⟩ := h.field
  have hc : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨⟨Real.log 2 + H, add_nonneg hc hH, ?_⟩, ⟨S, hS, ?_⟩⟩
  · intro k
    induction k with
    | zero => simp [height_zero, add_nonneg hc hH]
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      have hp : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ (by linarith)
      have hd : height (A.indicator u k) ≤ H * (q : ℝ) ^ k := by
        by_cases hk : k ∈ A
        · rw [Set.indicator_of_mem hk]; exact hu k
        · rw [Set.indicator_of_notMem hk, height_zero]; positivity
      refine (height_add_le _ _).trans ?_
      calc
        _ ≤ Real.log 2 * (q : ℝ) ^ k +
            ((Real.log 2 + H) * (q : ℝ) ^ k + H * (q : ℝ) ^ k) :=
          add_le_add (le_mul_of_one_le_right hc hp) (add_le_add ih hd)
        _ = (Real.log 2 + H) * ((q : ℝ) ^ k * 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hq' (by positivity)) (by positivity)
  · intro k
    apply sum_mem
    intro n _
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn]; exact hm n
    · rw [Set.indicator_of_notMem hn]; exact zero_mem _

end TruthMines.MahlerPeriods
