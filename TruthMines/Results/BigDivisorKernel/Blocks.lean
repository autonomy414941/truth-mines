module

public import TruthMines.Results.BigDivisorKernel.Statement
import Mathlib.Tactic.Ring

/-! Solving every reversed row by differences of suffix sums. -/

public section

namespace TruthMines.Results.BigDivisorKernel

open Finset


variable {n a : ℕ} {x t : ℚ} {y : ℕ → ℚ}

lemma split_suffix (h : a ≤ n) (y : ℕ → ℚ) :
    suffixSum n y a = y a + suffixSum n y (a+1) := by
  unfold suffixSum
  rw [sum_Ico_eq_sub _ (h.trans (Nat.le_succ n)),
    sum_Ico_eq_sub _ (Nat.succ_le_succ h), sum_range_succ y a]
  ring

lemma suffix_end (n : ℕ) (y : ℕ → ℚ) : suffixSum n y (n+1) = 0 := by
  simp [suffixSum]

lemma column_last (n : ℕ) (x b : ℚ) : column n x b n = x ^ n * b := by
  simp [column, sequence]

lemma column_after (x b : ℚ) (ha : n < a) : column n x b a = 0 := by
  have ha' := ha.trans (Nat.lt_succ_self a)
  simp [column, sequence, not_le.mpr ha, not_le.mpr ha']

lemma column_suffix (x b : ℚ) (h : a ≤ n) :
    suffixSum n (column n x b) a = x ^ a * b := by
  unfold suffixSum column
  rw [sum_Ico_eq_sub _ (h.trans (Nat.le_succ n)), sum_range_sub', sum_range_sub']
  simp [sequence, h]

lemma Block.base (h : Block n x t y) : (x-1)*suffixSum n y 0 = x*t := by
  rw [sub_mul, one_mul]
  exact h.2.1

lemma Block.suffix (h : Block n x t y) (ha : a ≤ n) :
    suffixSum n y a = x ^ a * suffixSum n y 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he := h.2.2 a ha
    simp only [row, Nat.add_sub_cancel] at he
    rw [← sub_eq_zero.mp he, ih (Nat.le_of_succ_le ha), pow_succ']
    ring

lemma Block.eq_column (h : Block n x t y) :
    y = column n x (suffixSum n y 0) := by
  funext a
  rcases lt_trichotomy a n with ha | rfl | ha
  · have h₁ := split_suffix ha.le y
    rw [h.suffix ha.le, h.suffix ha] at h₁
    unfold column
    rw [eq_sub_of_add_eq h₁.symm]
    simp [sequence, ha.le, show a + 1 ≤ n from ha]
  · rw [column_last, ← h.suffix le_rfl, split_suffix le_rfl, suffix_end, add_zero]
  · rw [h.1 a ha, column_after _ _ ha]

lemma column_block (n : ℕ) (x t b : ℚ) (hb : (x-1)*b = x*t) :
    Block n x t (column n x b) := by
  refine ⟨fun _ ha => column_after _ _ ha, ?_, ?_⟩
  · simp only [row, Nat.zero_sub, column_suffix _ _ (Nat.zero_le n), pow_zero, one_mul]
    rwa [sub_mul, one_mul] at hb
  · intro a ha
    rw [row, Nat.add_sub_cancel, column_suffix _ _ ha.le,
      column_suffix _ _ (show a + 1 ≤ n from ha), pow_succ']
    ring

lemma solve_block (n : ℕ) (x t : ℚ) (y : ℕ → ℚ) :
    Block n x t y ↔ ∃ b, (x-1)*b = x*t ∧ y = column n x b := by
  constructor
  · exact fun h => ⟨_, h.base, h.eq_column⟩
  · rintro ⟨b, hb, rfl⟩
    exact column_block n x t b hb

lemma solve_regular (n : ℕ) (x t : ℚ) (y : ℕ → ℚ) (hx : x ≠ 1) :
    Block n x t y ↔ y = column n x (x*t/(x-1)) := by
  rw [solve_block]
  have hd : x-1 ≠ 0 := sub_ne_zero.mpr hx
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [← hb, mul_div_cancel_left₀ _ hd]
  · exact fun h => ⟨_, mul_div_cancel₀ _ hd, h⟩

end TruthMines.Results.BigDivisorKernel
