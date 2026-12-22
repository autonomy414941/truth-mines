/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Endpoint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The initialized-path estimate

One data coordinate has mean zero by orthogonality to the history state.
The other coordinates are pinned by the input penalty at time zero.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T : ℕ}

/-- Sum of squared consecutive increments of a scalar path. -/
private def increments (z : Fin (T + 1) → ℂ) : ℝ :=
  ∑ i : Fin T, ‖z i.succ - z i.castSucc‖ ^ 2

private def lengthSum (z : Fin (T + 1) → ℂ) : ℝ :=
  ∑ i : Fin T, ‖z i.succ - z i.castSucc‖

private theorem distance_bound (z : Fin (T + 1) → ℂ) (i j : Fin (T + 1)) :
    ‖z i - z j‖ ≤ lengthSum z := by
  let u (k : ℕ) : ℂ := if h : k < T + 1 then z ⟨k, h⟩ else 0
  have hd (a b : Fin (T + 1)) (hab : a.val ≤ b.val) :
      ‖z b - z a‖ ≤ lengthSum z := by
    have ht : ∑ k ∈ Ico a.val b.val, (u (k + 1) - u k) = u b.val - u a.val := by
      rw [sum_Ico_eq_sub _ hab, sum_range_sub, sum_range_sub]
      abel
    calc
      ‖z b - z a‖ = ‖u b.val - u a.val‖ := by
        simp only [u, dite_eq_left a.isLt, dite_eq_left b.isLt]
      _ = ‖∑ k ∈ Ico a.val b.val, (u (k + 1) - u k)‖ := by rw [ht]
      _ ≤ ∑ k ∈ Ico a.val b.val, ‖u (k + 1) - u k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range T, ‖u (k + 1) - u k‖ := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => norm_nonneg _)
        have hb := b.isLt
        simp only [mem_Ico, mem_range] at hk ⊢
        omega
      _ = lengthSum z := by
        rw [← Fin.sum_univ_eq_sum_range]
        unfold lengthSum
        refine sum_congr rfl fun k _ => ?_
        have h₀ : k.val < T + 1 := Nat.lt_succ_of_lt k.isLt
        have h₁ : k.val + 1 < T + 1 := Nat.succ_lt_succ k.isLt
        simp only [u, dite_eq_left h₀, dite_eq_left h₁]
        rfl
  rcases le_total j.val i.val with h | h
  · exact hd j i h
  · rw [norm_sub_rev]
    exact hd i j h

private theorem lengthSum_sq_le (z : Fin (T + 1) → ℂ) :
    lengthSum z ^ 2 ≤ (T : ℝ) * increments z := by
  simpa [lengthSum, increments] using
    (sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin T))
      (fun _ => (1 : ℝ)) (fun i => ‖z i.succ - z i.castSucc‖))

/-- The squared displacement between any two times is at most T times
the total squared consecutive increment, by the scalar telescoping estimate. -/
theorem path_displacement_bound {ι : Type*} [Fintype ι] (v : Fin (T + 1) → ι → ℂ)
    (i j : Fin (T + 1)) :
    vectorNormSq (v i - v j) ≤ (T : ℝ) *
      ∑ k : Fin T, vectorNormSq (v k.succ - v k.castSucc) := by
  calc
    _ = ∑ x : ι, ‖v i x - v j x‖ ^ 2 := rfl
    _ ≤ ∑ x : ι, (T : ℝ) * increments (fun t => v t x) := by
      refine sum_le_sum fun x _ => ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (distance_bound (fun t => v t x) i j) 2).trans
        (lengthSum_sq_le (fun t => v t x))
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simp only [increments, vectorNormSq, Pi.sub_apply]
      exact sum_comm

private theorem zero_mean_bound (z : Fin (T + 1) → ℂ) (hz : ∑ j, z j = 0)
    (i : Fin (T + 1)) : ‖z i‖ ^ 2 ≤ (T : ℝ) * increments z := by
  have hsum : ∑ j : Fin (T + 1), (z i - z j) = ((T : ℂ) + 1) * z i := by
    simp [sum_sub_distrib, hz, nsmul_eq_mul, Nat.cast_add]
  have hnorm : ‖z i‖ ≤ lengthSum z := by
    have h : ((T : ℝ) + 1) * ‖z i‖ ≤ ((T : ℝ) + 1) * lengthSum z := calc
      ((T : ℝ) + 1) * ‖z i‖ = ‖∑ j : Fin (T + 1), (z i - z j)‖ := by
        rw [hsum, norm_mul]
        have hN : ‖(T : ℂ) + 1‖ = (T : ℝ) + 1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hN]
      _ ≤ ∑ j : Fin (T + 1), ‖z i - z j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (T + 1), lengthSum z := sum_le_sum fun j _ => distance_bound z i j
      _ = ((T : ℝ) + 1) * lengthSum z := by simp [nsmul_eq_mul, Nat.cast_add]
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < (T : ℝ) + 1)).mp h
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (lengthSum_sq_le z)

private theorem anchored_bound (z : Fin (T + 1) → ℂ) (i : Fin (T + 1)) :
    ‖z i‖ ^ 2 ≤ 2 * ‖z 0‖ ^ 2 + 2 * (T : ℝ) * increments z := by
  have hn : ‖z i‖ ≤ ‖z 0‖ + lengthSum z := by
    calc
      ‖z i‖ = ‖(z i - z 0) + z 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖z i - z 0‖ + ‖z 0‖ := norm_add_le _ _
      _ ≤ ‖z 0‖ + lengthSum z := by
        rw [add_comm]
        exact add_le_add_right (distance_bound z i 0) _
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [lengthSum_sq_le z, sq_nonneg (‖z 0‖ - lengthSum z)]

/-- Combining the pinned and mean-zero estimates in the data basis. -/
theorem initializedPath_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι) (v : Fin (T + 1) → ι → ℂ) (hzero : ∑ t, v t zero = 0) :
    ∑ t, vectorNormSq (v t) ≤ ((T : ℝ) + 1) *
      (2 * (∑ j, if j = zero then 0 else ‖v 0 j‖ ^ 2) +
        2 * (T : ℝ) * ∑ k : Fin T, vectorNormSq (v k.succ - v k.castSucc)) := by
  calc
    ∑ t, vectorNormSq (v t) = ∑ j : ι, ∑ t, ‖v t j‖ ^ 2 :=
      sum_comm
    _ ≤ ∑ j : ι, ((T : ℝ) + 1) *
        (2 * (if j = zero then 0 else ‖v 0 j‖ ^ 2) +
          2 * (T : ℝ) * increments (fun t => v t j)) := by
      refine sum_le_sum fun j _ => ?_
      rw [← show (∑ _ : Fin (T + 1), (1 : ℝ)) = (T : ℝ) + 1 by simp [Nat.cast_add],
        sum_mul]
      refine sum_le_sum fun i _ => ?_
      by_cases hj : j = zero
      · subst j
        simp only [ite_true, mul_zero, zero_add, one_mul]
        have h := zero_mean_bound (fun t => v t zero) hzero i
        have hnonneg : 0 ≤ (T : ℝ) * increments (fun t => v t zero) :=
          mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      · simpa [hj] using anchored_bound (fun t => v t j) i
    _ = _ := by
      have he : (∑ j : ι, increments (fun t => v t j)) =
          ∑ k : Fin T, vectorNormSq (v k.succ - v k.castSucc) := by
        simp only [increments, vectorNormSq, Pi.sub_apply]
        exact sum_comm
      simp only [← mul_sum, sum_add_distrib, he]

private def zeroPad (z : Fin (T + 1) → ℂ) : Fin (T + 1 + 1) → ℂ :=
  Fin.cases 0 z

private theorem increments_zeroPad (z : Fin (T + 1) → ℂ) :
    increments (zeroPad z) = ‖z 0‖ ^ 2 + increments z := by
  unfold increments
  rw [Fin.sum_univ_succ]
  have hidx (k : Fin T) : k.succ.castSucc = k.castSucc.succ := Fin.ext rfl
  simp only [zeroPad, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, hidx, sub_zero]

private theorem zeroPad_point_bound (z : Fin (T + 1) → ℂ) (i : Fin (T + 1)) :
    ‖z i‖ ^ 2 ≤ ((T : ℝ) + 1) * (‖z 0‖ ^ 2 + increments z) := by
  have h : ‖z i‖ ≤ lengthSum (zeroPad z) := by
    simpa [zeroPad] using distance_bound (zeroPad z) i.succ 0
  have h' := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (lengthSum_sq_le (zeroPad z))
  simpa only [increments_zeroPad, Nat.cast_add, Nat.cast_one] using h'

/-- Add a zero-valued site to the start of every scalar coordinate path, then
apply the telescoping estimate to all coordinates in the moving data frame. -/
theorem anchoredPath_mass {ι : Type*} [Fintype ι] (v : Fin (T + 1) → ι → ℂ) :
    ∑ t, vectorNormSq (v t) ≤ ((T : ℝ) + 1) ^ 2 *
      (vectorNormSq (v 0) + ∑ k : Fin T, vectorNormSq (v k.succ - v k.castSucc)) := by
  have he : (∑ j : ι, increments (fun t => v t j)) =
      ∑ k : Fin T, vectorNormSq (v k.succ - v k.castSucc) := by
    simp only [increments, vectorNormSq, Pi.sub_apply]
    exact sum_comm
  have hv : (∑ j : ι, ‖v 0 j‖ ^ 2) = vectorNormSq (v 0) := rfl
  calc
    _ ≤ ∑ _ : Fin (T + 1), ∑ j : ι,
        ((T : ℝ) + 1) * (‖v 0 j‖ ^ 2 + increments (fun t => v t j)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => zeroPad_point_bound (fun t => v t j) i
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← mul_sum, sum_add_distrib, hv, he]
      rw [pow_two, mul_assoc]

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
