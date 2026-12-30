module

public import TruthMines.Results.DworkWalks.Statement
import TruthMines.Results.DworkWalks.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Parity and the number of missing letters at the deepest step. -/

public section

namespace TruthMines.Results.DworkWalks

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem correction_even (x : ℤ) : ∃ y : ℤ, x ^ 2 - x = 2 * y := by
  have h : x = 2 * (x / 2) ∨ x = 2 * (x / 2) + 1 := by omega
  rcases h with h | h
  · exact ⟨x / 2 * (x - 1), by linear_combination (x - 1) * h⟩
  · exact ⟨x / 2 * x, by linear_combination x * h⟩

theorem norm_even (D : ZMod p → ℤ) (hD : (∑ i, D i) = 0) :
    ∃ y : ℤ, (∑ i, D i ^ 2) = 2 * y := by
  choose y hy using fun i => correction_even (D i)
  refine ⟨∑ i, y i, ?_⟩
  have he : (∑ i, (D i ^ 2 - D i)) = ∑ i, 2 * y i := sum_congr rfl fun i _ => hy i
  rwa [sum_sub_distrib, hD, sub_zero, ← mul_sum] at he

theorem level_norm (hp : p ≠ 2) (D : ZMod p → ℤ) (hD : (∑ i, D i) = 0)
    (hb : Bounded D 1) : (∑ i, D i ^ 2) ≤ 6 := by
  have hn := norm_le hp D hD hb
  have h : (∑ i, D i ^ 2) < 8 := by
    by_contra! hh
    have hu : 0 ≤ (p : ℤ) + 1 := by omega
    nlinarith only [hn, mul_le_mul_of_nonneg_left hh hu]
  obtain ⟨y, hy⟩ := norm_even D hD
  omega

theorem missing_sum (D : ZMod p → ℤ) :
    (∑ i, if D i = -1 then (2 : ℤ) else 0) = 2 * (missing D).card := by
  rw [← sum_filter, sum_const]
  simp [missing, mul_comm]

theorem correction_lower (x : ℤ) :
    (if x = -1 then 2 else 0) ≤ x ^ 2 - x := by
  by_cases h : x = -1
  · subst x
    decide
  rw [ite_eq_right h]
  rcases le_or_gt x 0 with h0|h0
  · exact sub_nonneg.mpr (h0.trans (sq_nonneg x))
  · have h1 : 0 ≤ x - 1 := by omega
    nlinarith [mul_nonneg h0.le h1]

theorem missing_bound (D : ZMod p → ℤ) (hD : (∑ i, D i) = 0)
    (h6 : (∑ i, D i ^ 2) ≤ 6) :
    (missing D).card ≤ 3 ∧ ((missing D).card = 3 → ∀ i, |D i| ≤ 1) := by
  have hl := sum_le_sum (s := (univ : Finset (ZMod p))) fun i _ => correction_lower (D i)
  rw [missing_sum, sum_sub_distrib, hD] at hl
  refine ⟨by omega, ?_⟩
  intro hc i
  by_contra! hi
  have ho : ¬ (-(1 : ℤ) ≤ D i ∧ D i ≤ 1) := fun h => (not_le.mpr hi) (abs_le.mpr h)
  have he : (if D i = -1 then 2 else 0) < D i ^ 2 - D i := by
    rw [ite_eq_right (show D i ≠ -1 by omega)]
    rcases lt_or_gt_of_ne (show D i ≠ 0 by omega) with h0|h0
    · nlinarith [sq_nonneg (D i)]
    · have h1 : 0 < D i - 1 := by omega
      nlinarith [mul_pos h0 h1]
  have hlt := sum_lt_sum (s := (univ : Finset (ZMod p))) (fun j _ =>
    correction_lower (D j)) ⟨i, mem_univ i, he⟩
  rw [missing_sum, sum_sub_distrib, hD] at hlt
  omega

end TruthMines.Results.DworkWalks
