module

import Mathlib.Algebra.BigOperators.Field
public import TruthMines.Results.Composition.Histograms

/-!
# Comparison of the Shannon and collision bounds
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q s : ℕ}

theorem normalized (hq : 2 ≤ q) (s : ℕ) :
    ∑ u ∈ histograms q s, likelihood s u = 1 := by
  have hn : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold likelihood
  rw [← sum_div,total_size,div_self (by positivity)]

theorem probability (hq : 2 ≤ q) (s : ℕ) :
    inverseChance q s * (∑ u ∈ histograms q s, likelihood s u ^ 2) = 1 := by
  have hn : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hc := ties_pos hq s
  simp only [likelihood, div_pow,← sum_div,← collision_sum]
  rw [inverseChance,← pow_mul,Nat.mul_comm s 2]
  field_simp

theorem entropy_lower (hq : 2 ≤ q) (hs : 2 ≤ s) :
    log (inverseChance q s) / s ≤ benchmark q s := by
  let a := inverseChance q s
  have ha : 0 < a := zero_lt_one.trans (prefix_gt hq hs)
  have hn : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h (u) (hu : u ∈ histograms q s) :
      likelihood s u * (1+log a) - a * likelihood s u ^ 2 ≤ negMulLog (likelihood s u) := by
    have hl : 0 < likelihood s u :=
      div_pos (Nat.cast_pos.mpr (fiber_pos (mem_histograms.mp hu))) (by positivity)
    have he := log_le_sub_one_of_pos (mul_pos ha hl)
    rw [log_mul ha.ne' hl.ne'] at he
    unfold negMulLog
    linarith [mul_le_mul_of_nonneg_left he hl.le]
  have hi := sum_le_sum h
  rw [sum_sub_distrib,← sum_mul,← mul_sum, normalized hq,one_mul] at hi
  unfold a at hi
  rw [probability hq,add_sub_cancel_left] at hi
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

end TruthMines.Results.Composition
