module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fintype.BigOperators

/-!
# Vanishing of a cyclic array

A cyclic array has zero squared norm if each entry is assembled from
its three coordinate sections at one index, and each section is orthogonal
to the corresponding fibers. Only entries in the support require the
assembly identity.
-/

@[expose] public section

open Finset
namespace TruthMines.ReciprocalIsotropy

variable {ι : Type*} [Fintype ι]

private lemma rotate_sum (X : ι → ι → ι → ℝ) :
    (∑ k, ∑ j, ∑ i, X j k i) = ∑ k, ∑ j, ∑ i, X i j k := by
  calc
    _ = ∑ k, ∑ i, ∑ j, X j k i := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem cyclic_vanishing {w : ι → ℝ} (hw : ∀ i, 0 < w i) (l : ι) (D : ι → ι → ι → ℝ)
    (hrot : ∀ i j k, D i j k = D j k i)
    (hsec : ∀ i j k, D i j k ≠ 0 → D i j k = D l j k + D l k i + D l i j)
    (hort : ∀ j k, D l j k ≠ 0 → (∑ i, w i * D i j k) = 0) :
    ∀ i j k, D i j k = 0 := by
  let X i j k := w i * w j * w k * D i j k * D l j k
  let Y i j k := w i * w j * w k * D i j k ^ 2
  have he (i j k : ι) : Y i j k = X i j k + X j k i + X k i j := by
    unfold Y X
    rw [← hrot i j k, hrot k i j]
    by_cases h : D i j k = 0
    · simp [h]
    · linear_combination w i * w j * w k * D i j k * hsec i j k h
  have hz : (∑ k, ∑ j, ∑ i, X i j k) = 0 := by
    refine sum_eq_zero fun k _ => sum_eq_zero fun j _ => ?_
    by_cases h : D l j k = 0
    · simp [X, h]
    · rw [← zero_mul (w j * w k * D l j k), ← hort j k h, sum_mul]
      exact sum_congr rfl fun _ _ => by unfold X; ring
  have hr := rotate_sum (fun i j k => X j k i)
  have hy : (∑ k, ∑ j, ∑ i, Y i j k) = 0 := by
    simp_rw [he, sum_add_distrib]
    rw [hr, rotate_sum X, hz]
    norm_num
  have hp (i j k : ι) : 0 ≤ Y i j k := mul_nonneg
    (mul_nonneg (mul_nonneg (hw i).le (hw j).le) (hw k).le) (sq_nonneg _)
  intro i j k
  have hh := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ =>
    sum_nonneg fun i _ => hp i j k).mp hy k (mem_univ _)
  have hj := (sum_eq_zero_iff_of_nonneg fun j _ =>
    sum_nonneg fun i _ => hp i j k).mp hh j (mem_univ _)
  have hi := (sum_eq_zero_iff_of_nonneg fun i _ => hp i j k).mp hj i (mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left
    (mul_pos (mul_pos (hw i) (hw j)) (hw k)).ne')

end TruthMines.ReciprocalIsotropy
