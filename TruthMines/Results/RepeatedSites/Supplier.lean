module

public import TruthMines.Results.RepeatedSites.Statement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

/-- Tangency to the square root at one, summed against a nonnegative
weight vector. The distance expression is automatically nonnegative. -/
private theorem coordinate {J : Type} [Fintype J] (y : J → ℝ) (j : J) :
    y j - (∑ u, y u ^ 2) / 2 ≤ 1 - √(1 - 2 * y j + ∑ u, y u ^ 2) := by
  have h : 0 ≤ 1 - 2 * y j + ∑ u, y u ^ 2 := by
    have ht : y j ^ 2 ≤ ∑ u, y u ^ 2 :=
      single_le_sum (f := fun u => y u ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    nlinarith [sq_nonneg (1 - y j)]
  linarith [Real.sq_sqrt h, sq_nonneg (1 - √(1 - 2 * y j + ∑ u, y u ^ 2))]

theorem supplier_bound : Claim.supplier := by
  intro J _ n k hk hsum
  let u : J → ℝ := fun j => n j
  let V := ∑ j, u j ^ 2
  let D := √(k * V)
  have hV : k ≤ V := by
    rw [← hsum]
    refine sum_le_sum fun j _ => ?_
    change (n j : ℝ) ≤ (n j : ℝ) ^ 2
    exact_mod_cast (show n j ≤ (n j) ^ 2 from Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hD : D ^ 2 = k * V := Real.sq_sqrt (mul_nonneg hk.le (hk.le.trans hV))
  have hkD : k ≤ D := by
    have h : 0 ≤ D := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hV hk.le]
  have hDp := hk.trans_le hkD
  have hDV : D ≤ V := by
    nlinarith [mul_le_mul_of_nonneg_right hV (hk.le.trans hV)]
  let y : J → ℝ := fun j => u j / D
  have hnorm : (∑ j, y j ^ 2) = 1 / k := by
    simp only [y, div_pow, ← sum_div]
    change V / D ^ 2 = _
    rw [div_eq_div_iff (by positivity) hk.ne', hD]; ring
  refine ⟨y, fun j => by dsimp [y, u]; positivity, ?_, hnorm, ?_⟩
  · simp only [y, u, ← sum_div, hsum]
    exact (div_le_one hDp).mpr hkD
  have hv : 1 ≤ ∑ j, (n j : ℝ) * y j := by
    change 1 ≤ ∑ j, u j * (u j / D)
    simp only [← mul_div_assoc, ← sq, ← sum_div]
    exact (one_le_div hDp).mpr hDV
  calc
    _ ≤ ∑ j, (n j : ℝ) * (y j - (∑ i, y i ^ 2) / 2) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, hnorm]
      have h : k * (1 / k / 2) = 1 / 2 := by field_simp
      linarith
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (coordinate y j) (by positivity)

end TruthMines.Results.RepeatedSites
