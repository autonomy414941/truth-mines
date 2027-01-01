module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Weighted variance on a finite set -/

@[expose] public section

namespace TruthMines.Core.Analysis

/-- Weighted Cauchy–Schwarz for a finite set with nonnegative weights. -/
theorem weighted_sum_sq_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
  · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

/-- At equality each point of positive weight equals the weighted mean. -/
theorem eq_weighted_mean_of_sq_eq {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : 0 < ∑ i ∈ s, w i)
    (heq : (∑ i ∈ s, w i * x i) ^ 2 = (∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2)
    (i : ι) (hi : i ∈ s) (hwi : 0 < w i) :
    x i = (∑ j ∈ s, w j * x j) / (∑ j ∈ s, w j) := by
  let c := (∑ j ∈ s, w j * x j) / (∑ j ∈ s, w j)
  have hvar : (∑ j ∈ s, w j) * (∑ j ∈ s, w j * (x j - c) ^ 2) = 0 := by
    have hexp (j : ι) : w j * (x j - c) ^ 2 =
        w j * x j ^ 2 - 2 * c * (w j * x j) + c ^ 2 * w j := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [c]
    field_simp [ne_of_gt hs]
    linarith
  have hzero := (mul_eq_zero.mp hvar).resolve_left (ne_of_gt hs)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (hw j hj) (sq_nonneg (x j - c)))).mp hzero i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt hwi)))

end TruthMines.Core.Analysis
