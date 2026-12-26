module

public import TruthMines.Results.AnalyticSpread.Perturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Breaking ties by squared length

Squared length is strictly increasing on comparable nonnegative
vectors, and strictly convex along every nonconstant segment.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AnalyticSpread

open Finset

variable {W : Type} [Fintype W]

def energy (u : W → ℝ) : ℝ := ∑ i, u i ^ 2

theorem energy_continuous : Continuous (energy (W := W)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

theorem energy_mono {u v : W → ℝ} (h : 0 ≤ u) (hl : u ≤ v) (hne : u ≠ v) :
    energy u < energy v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hn : ∀ i, 0 ≤ u i := h
  have hi' := lt_of_le_of_ne (hl i) hi
  exact sum_lt_sum (fun j _ => by nlinarith [hl j, hn j])
    ⟨i, mem_univ _, by nlinarith [hn i]⟩

theorem energy_strict {u v : W → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : a + b = 1) (hne : u ≠ v) :
    energy (a • u + b • v) < a * energy u + b * energy v := by
  have eq (i : W) : a * u i ^ 2 + b * v i ^ 2 - (a * u i + b * v i) ^ 2 =
      a * b * (u i - v i) ^ 2 := by
    rw [show b = 1 - a by linarith]
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  simp only [energy, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
  · rw [← sub_nonneg, eq]
    exact mul_nonneg (mul_pos ha hb).le (sq_nonneg _)
  rw [← sub_pos, eq]
  exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))

end TruthMines.Results.AnalyticSpread
