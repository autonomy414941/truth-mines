module

public import TruthMines.Results.IntegerCapacity.Growth

/-! Estimates for the size of the original binary expansion tree. -/

@[expose] public noncomputable section

open TruthMines.Results.IntegerCapacity
namespace TruthMines.Results.OddCycleCapacity

abbrev width (k m : ℕ) := dimension 2 k m
def size (k m : ℕ) := (width k m : ℝ)

variable {k m i j : ℕ}

theorem size_pos (k m : ℕ) : 0 < size k m := by
  unfold size
  exact_mod_cast dimension_pos 2 k m

theorem width_step (hm : 0 < m) (h : m < k) :
    width k m = width k (m+1) + width k (2*m) := by
  unfold width
  rw [dimension, ite_eq_left (by omega)]

theorem width_stop (h : k ≤ m) : width k m = 1 := by
  unfold width
  rw [dimension, ite_eq_right (by omega)]

theorem size_step (hm : 0 < m) (h : m < k) :
    size k m = size k (m+1) + size k (2*m) := by
  simp only [size, width_step hm h, Nat.cast_add]

theorem width_lower (k m : ℕ) (hm : 0 < m) : k+1 ≤ width k m + m := by
  induction m using (dimension.induct 2 k) with
  | case1 m hs ih _ =>
    rw [width_step hm hs.2.2]
    have h : k+1 ≤ width k (m+1) + (m+1) := ih (by omega)
    have h' : 0 < width k (2*m) := dimension_pos _ _ _
    omega
  | case2 m hs =>
    rw [width_stop (by omega)]
    omega

private theorem next_le (k : ℕ) (hm : 0 < m) : width k (m+1) ≤ width k m := by
  by_cases h : m < k
  · rw [width_step hm h]
    omega
  · rw [width_stop (by omega), width_stop (by omega)]

theorem width_anti (k : ℕ) (hi : 0 < i) (h : i ≤ j) : width k j ≤ width k i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (next_le k (by omega)).trans ih

private theorem interval (k : ℕ) (hi : 0 < i) (h : i ≤ j) :
    width k i ≤ width k j + (j-i) * width k (2*i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show j+1-i = j-i+1 by omega, Nat.add_mul, one_mul]
    by_cases h' : j < k
    · rw [width_step (by omega) h'] at ih
      have := width_anti k (show 0 < 2*i by omega) (show 2*i ≤ 2*j by omega)
      omega
    · rw [width_stop (show k ≤ j by omega)] at ih
      rw [width_stop (by omega : k ≤ j+1)]
      omega

/-- There are at most m times as many leaves at m+1 as at 2m. -/
theorem size_tail (k : ℕ) (hm : 0 < m) :
    size k (m+1) ≤ m * size k (2*m) := by
  have h := interval k hm (show m ≤ 2*m by omega)
  rw [show 2*m-m = m by omega] at h
  have h' : width k (m+1) ≤ m * width k (2*m) := by
    by_cases hmk : m < k
    · rw [width_step hm hmk] at h
      omega
    · rw [width_stop (show k ≤ m+1 by omega), width_stop (by omega : k ≤ 2*m)]
      omega
  unfold size
  exact_mod_cast h'

theorem size_compare (k : ℕ) (hm : 0 < m) :
    size k (2*m) ≤ 3 * size k (2*(m+1)) := by
  have h := interval k (show 0 < 2*m by omega) (show 2*m ≤ 2*(m+1) by omega)
  have h' := width_anti k (show 0 < 2*(m+1) by omega) (show 2*(m+1) ≤ 2*(2*m) by omega)
  rw [show 2*(m+1)-2*m = 2 by omega] at h
  have hh : width k (2*m) ≤ 3 * width k (2*(m+1)) := by omega
  unfold size
  exact_mod_cast hh

end TruthMines.Results.OddCycleCapacity
