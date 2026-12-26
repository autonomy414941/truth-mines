module

public import TruthMines.Results.StabilizerEnergy.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy
noncomputable section

variable {n m : ℕ}

/-! ## Real inequality for the polynomial filter -/

/-- On the low interval the filter has at least a fixed weight. Positive
contributions above the mean cut are exponentially suppressed. -/
theorem filter_point {M a s e w : ℝ} (p : ℕ) (hm : 0 < M) (ha : 0 ≤ a) (hs : 0 < s)
    (hcut : a + 16 * s ≤ 1) (he : e ≤ M) (hw : 0 ≤ w) :
    M * (M - a * M) ^ p * (4 * s) * (if e ≤ a * M then w else 0) +
      (e - (a + 8 * s) * M) * ((M - e) ^ p * w) ≤
      M * (M - a * M) ^ p * (1 - 4 * s) ^ p * w := by
  have ht : 0 ≤ M - e := sub_nonneg.mpr he
  have hm' : 0 ≤ M - a * M := by
    rw [← one_sub_mul]
    exact mul_nonneg (by linarith only [hs, hcut]) hm.le
  have hq : 0 ≤ 1 - 4 * s := by linarith only [ha, hs, hcut]
  have hp : 0 ≤ M * (M - a * M) ^ p * (1 - 4 * s) ^ p * w := by positivity
  split
  next hl =>
    apply le_trans _ hp
    have hh : M * (4 * s) ≤ (a + 8 * s) * M - e := by
      linarith only [hl, mul_pos hs hm]
    have hk := mul_le_mul hh
      (pow_le_pow_left₀ hm' (sub_le_sub_left hl M) p) (pow_nonneg hm' p)
      ((show 0 ≤ M * (4 * s) by positivity).trans hh)
    linarith only [mul_le_mul_of_nonneg_right hk hw]
  next =>
    rw [mul_zero, zero_add]
    by_cases hab : e ≤ (a + 8 * s) * M
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (by positivity)).trans hp
    have hq' : M - e ≤ (M - a * M) * (1 - 4 * s) := by
      linarith only [hab, mul_pos hs hm, mul_nonneg (mul_nonneg ha hm.le) hs.le]
    have hle : e - (a + 8 * s) * M ≤ M := sub_le_self _ (by positivity) |>.trans he
    have hb := pow_le_pow_left₀ ht hq' p
    rw [mul_pow] at hb
    rw [← mul_assoc, mul_assoc M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hle hb (pow_nonneg ht _) hm.le) hw

theorem filter_compare {ι : Type} [Fintype ι] {M a s : ℝ} (p : ℕ) (hm : 0 < M) (ha : 0 ≤ a)
    (hs : 0 < s) (hcut : a + 16 * s ≤ 1) (E w : ι → ℝ) (he : ∀ i, E i ≤ M)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (h : 0 ≤ ∑ i, (E i - (a + 8 * s) * M) * ((M - E i) ^ p * w i)) :
    4 * s * ∑ i with E i ≤ a * M, w i ≤ (1 - 4 * s) ^ p := by
  have hsum := sum_le_sum (s := univ) fun i _ =>
    filter_point p hm ha hs hcut (he i) (hw i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ht, mul_one, ← sum_filter] at hsum
  have hp : 0 < M - a * M := by
    rw [← one_sub_mul]
    exact mul_pos (by linarith only [hs, hcut]) hm
  apply le_of_mul_le_mul_left _ (mul_pos hm (pow_pos hp p))
  rw [← mul_assoc]
  exact (le_add_of_nonneg_right h).trans hsum

end
end TruthMines.Results.StabilizerEnergy
