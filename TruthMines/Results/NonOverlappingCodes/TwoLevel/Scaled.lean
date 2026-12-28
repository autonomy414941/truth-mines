/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Rounding

/-!
# Profiles in units of powers of the left root

The left counts now sum to one. The right sequence includes the value of
the objective at index `n` and the constant term `-1` at zero.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

open Finset

noncomputable section

def delay (b : ℕ → ℝ) (i j : ℕ) : ℝ := if i ≤ j then b (j-i) else 0

structure Scaled (n : ℕ) (a b : ℕ → ℝ) : Prop where
  length : 4 ≤ n
  left : ∀ i, 0 ≤ a i
  right : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ b i
  start : b 0 = -1
  mass : ∑ i ∈ Icc 1 (n-1), a i = 1
  step : ∀ m, 2 ≤ m → m ≤ n →
    b m + (if m < n then a m else 0) = ∑ i ∈ Icc 1 (m-1), a i * b (m-i)

namespace Scaled

variable {n : ℕ} {a b : ℕ → ℝ} (f : Scaled n a b)
include f

lemma full_step {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    b m = ∑ i ∈ Icc 1 (n-1), a i * delay b i m := by
  have h := f.step m hm hmn
  by_cases hlt : m < n
  · rw [ite_eq_left hlt] at h
    have hs : ∑ i ∈ Icc 1 (n-1), a i * delay b i m =
        ∑ i ∈ Icc 1 m, a i * delay b i m := by
      refine (sum_subset (Icc_subset_Icc le_rfl (show m ≤ n-1 by omega)) ?_).symm
      intro i hi hnot
      simp only [mem_Icc] at hi hnot
      simp [delay, show ¬i ≤ m by omega]
    have hi : Icc 1 m = insert m (Icc 1 (m-1)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, hi, sum_insert (by simp; omega)]
    have he : ∑ i ∈ Icc 1 (m-1), a i * delay b i m =
        ∑ i ∈ Icc 1 (m-1), a i * b (m-i) := by
      refine sum_congr rfl fun i hmem => ?_
      have := mem_Icc.mp hmem
      rw [delay, ite_eq_left (by omega)]
    rw [he, ← h, delay, ite_eq_left le_rfl, Nat.sub_self, f.start]
    ring
  · obtain rfl : m = n := by omega
    rw [ite_eq_right (by omega), add_zero] at h
    rw [h]
    refine sum_congr rfl fun i hmem => ?_
    have := mem_Icc.mp hmem
    rw [delay, ite_eq_left (by omega)]

lemma total_two : ∑ i ∈ Icc 2 (n-1), a i = 1 - a 1 := by
  have hn := f.length
  have hi : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have h := f.mass
  rw [hi, sum_insert (by simp)] at h
  linarith

lemma total_three : ∑ i ∈ Icc 3 (n-1), a i = 1 - a 1 - a 2 := by
  have hn := f.length
  have hi : Icc 2 (n-1) = insert 2 (Icc 3 (n-1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have h := f.total_two
  rw [hi, sum_insert (by simp)] at h
  linarith

lemma sep_one {j : ℕ} (hj : 1 ≤ j) (hjn : j+1 ≤ n) :
    b (j+1) = a 1 * b j + ∑ i ∈ Icc 2 (n-1), a i * delay b i (j+1) := by
  have hn := f.length
  have hi : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [f.full_step (by omega) hjn, hi, sum_insert (by simp)]
  simp [delay]

lemma sep_two {j : ℕ} (hjn : j+2 ≤ n) :
    b (j+2) = a 1 * b (j+1) + a 2 * b j +
      ∑ i ∈ Icc 3 (n-1), a i * delay b i (j+2) := by
  have hn := f.length
  have hi : Icc 2 (n-1) = insert 2 (Icc 3 (n-1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [f.sep_one (by omega) hjn, hi, sum_insert (by simp)]
  simp [delay, add_assoc]

lemma right_le {j : ℕ} (hj : j ≤ n) : b j ≤ b 1 := by
  have hn := f.length
  have h1 := f.right 1 le_rfl (by omega)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj2 : 2 ≤ j
    · rw [f.full_step hj2 hj]
      calc
        _ ≤ ∑ i ∈ Icc 1 (n-1), a i * b 1 := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (f.left i)
          have := mem_Icc.mp hi
          unfold delay
          split
          · exact ih _ (by omega) (by omega)
          · exact h1
        _ = b 1 := by rw [← sum_mul, f.mass, one_mul]
    · interval_cases j
      · rw [f.start]; linarith
      · exact le_rfl

lemma backward {j : ℕ} (hj : 1 ≤ j) (hjn : j+1 ≤ n) :
    b (j+1) ≤ a 1 * b j + (1-a 1) * b 1 := by
  rw [f.sep_one hj hjn, ← f.total_two, sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (f.left i))
  unfold delay
  split
  · exact f.right_le (by omega)
  · exact f.right 1 le_rfl (by omega)

end Scaled
end

end TruthMines.NonOverlappingCodes.TwoLevel
