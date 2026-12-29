module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-sided dyadic estimate

Each position contributes at most four units across all dyadic
scales together. Its contribution controls both the sum of small
positions and the count of positions in a multiplicative window.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open Finset
open scoped Classical

def density (d n : ℕ) : ℝ := if d < n then (d : ℝ) / n else (n : ℝ) / d

private def potential (d n : ℕ) : ℝ :=
  if d < n then 2 * ((d : ℝ) / n) else 4 - (n : ℝ) / d

theorem density_nonneg (d n : ℕ) : 0 ≤ density d n := by
  unfold density
  split <;> positivity

private theorem bounds (d n : ℕ) (hn : 0 < n) :
    0 ≤ potential d n ∧ potential d n ≤ 4 := by
  unfold potential
  split
  next h =>
    have hh : (d : ℝ) / n ≤ 1 :=
      (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast h.le)
    exact ⟨by positivity,by linarith⟩
  next h =>
    have hd := hn.trans_le (le_of_not_gt h)
    have hh : (n : ℝ) / d ≤ 1 :=
      (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast (le_of_not_gt h))
    have : 0 ≤ (n : ℝ) / d := by positivity
    constructor <;> linarith

private theorem descend (d n : ℕ) (hn : 0 < n) :
    density d n + potential d (n*2) ≤ potential d n := by
  have he : 2 * ((d : ℝ) / (n*2 : ℕ)) = (d : ℝ) / n := by
    push_cast
    ring
  unfold density potential
  by_cases h : d < n
  · rw [ite_eq_left h, ite_eq_left (by omega : d < n*2), ite_eq_left h, he]
    linarith
  rw [ite_eq_right h, ite_eq_right h]
  split
  next h' =>
    rw [he]
    have hd := hn.trans_le (le_of_not_gt h)
    have ha : (n : ℝ) / d ≤ 1 :=
      (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast le_of_not_gt h)
    have hb : (d : ℝ) / n ≤ 2 :=
      (div_le_iff₀ (by exact_mod_cast hn)).mpr (by exact_mod_cast (show d ≤ 2*n by omega))
    linarith
  next =>
    push_cast
    rw [mul_div_right_comm]
    linarith

theorem density_sum (d t : ℕ) : ∑ r ∈ range t, density d (2^r) ≤ 4 := by
  have aux (k : ℕ) : (∑ r ∈ range k, density d (2^r)) + potential d (2^k) ≤ 4 := by
    induction k with
    | zero => rw [sum_range_zero, zero_add]; exact (bounds d _ (by positivity)).2
    | succ k ih =>
      rw [sum_range_succ, pow_succ, add_assoc]
      exact (add_le_add le_rfl (descend d _ (by positivity))).trans ih
  exact (le_add_of_nonneg_right (bounds d (2^t) (by positivity)).1).trans (aux _)

theorem density_weight {d n W : ℕ} (hn : 0 < n) (hW : 1 ≤ W) (hd : d ≤ W*n) :
    (d : ℝ) ≤ (W : ℝ)^2 * n * density d n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  unfold density
  split
  next =>
    rw [mul_assoc, mul_div_cancel₀ _ hn'.ne']
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hW')
  next h =>
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hn.trans_le (le_of_not_gt h)
    rw [← mul_div_assoc, le_div_iff₀ hd']
    have hh : (d : ℝ) ≤ W * (n : ℝ) := by exact_mod_cast hd
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2]

theorem density_count {d n W : ℕ} (hn : 0 < n) (hnd : n ≤ d) (hd : d ≤ W*n) :
    (1 : ℝ) ≤ (W : ℝ) * density d n := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hn.trans_le hnd
  rw [density, ite_eq_right hnd.not_gt, ← mul_div_assoc, one_le_div hd']
  exact_mod_cast hd

end TruthMines.SparseSeries
