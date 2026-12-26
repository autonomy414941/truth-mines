module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of the missing words

In a block of length sixteen we use all words with at most one
exceptional letter, apart from the loss in the recursive codes.
These estimates pay for both losses within a reciprocal error term.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

private theorem power_increase {x y : ℝ} (hy : 0 ≤ y) (le : y ≤ x) (k : ℕ) :
    x^(k+1) - y^(k+1) ≤ (k+1 : ℝ) * x^k * (x-y) := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr le)
  calc ∑ i ∈ range (k+1), x^i * y^(k+1-1-i)
      ≤ ∑ _ ∈ range (k+1), x^k := by
        apply sum_le_sum
        intro i hi
        have ik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy le _)
          (pow_nonneg (hy.trans le) i)).trans_eq (by rw [← pow_add]; congr 1; omega)
    _ = _ := by simp

private theorem factor {q : ℝ} (h : 64 ≤ q) :
    (q+1/2)^15 ≤ q^15 + 16 * q^14 := by
  have pos : 0 < q := by linarith
  have u := power_increase pos.le (by linarith : q ≤ q+1/2) 14
  apply le_of_mul_le_mul_right _ (show 0 < q-7 by linarith)
  have m := mul_le_mul_of_nonneg_right u (show 0 ≤ q+1/2 by positivity)
  have b := mul_le_mul_of_nonneg_right h (pow_nonneg pos.le 14)
  norm_num at m
  linarith only [m, b, pow_nonneg pos.le 14]

theorem estimate {q : ℝ} (h : 64 ≤ q) :
    (q+1/2 - 32/q)^16 ≤ q^15 * (q+8 - 2*(192/q)) := by
  have pos : 0 < q := by linarith
  have lt : 32/q ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
  let x := q+1/2-32/q
  have le : q ≤ x := by unfold x; linarith
  have upper : x ≤ q+1/2 := sub_le_self _ (by positivity)
  have a := power_increase pos.le le 15
  have b := (pow_le_pow_left₀ (pos.le.trans le) upper 15).trans (factor h)
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b
    (by norm_num : (0 : ℝ) ≤ 16)) (sub_nonneg.mpr le)
  norm_num at a
  calc x^16
      ≤ q^16 + 16 * (q^15 + 16*q^14) * (x-q) := by linarith only [a,t]
    _ ≤ _ := by
      unfold x
      field_simp
      linarith only [pow_nonneg pos.le 14]

end TruthMines.Results.TriangularCapacity
