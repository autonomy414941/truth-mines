module

public import TruthMines.Results.BlackwellInterleave.Scale
public import TruthMines.Results.BinaryMultiplyingChannel.Numbers

/-!
# Rational bounds for the payoffs

Use finite partial sums for all entropy lower bounds. The rate
calculation includes the empirical-frequency tolerance, the two
multiplicative losses, and the unused reserve in the raw block.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

private theorem gap_entropy : 10.095175 ≤ ent 9 6 := by
  apply ent_lower (by norm_num) (by norm_num) 12
  norm_num [partialLog,sum_range_succ]

private theorem orientation_entropy : 9.1245918 ≤ ent 9 5 := by
  apply ent_lower (by norm_num) (by norm_num) 12
  norm_num [partialLog,sum_range_succ]

private theorem location_entropy : 3.3650583 ≤ ent 3 2 := by
  apply ent_lower (by norm_num) (by norm_num) 10
  norm_num [partialLog,sum_range_succ]

theorem opening_entropy : 17.9619123 ≤ ent 20 9 := by
  apply ent_lower (by norm_num) (by norm_num) 13
  norm_num [partialLog,sum_range_succ]

theorem gap_estimate : 0.0837326 ≤ gapGain := by
  unfold gapGain toll target
  linarith [gap_entropy,log_two_lt_d9]

theorem trio_estimate : 0.1143236 ≤ trioGain - slack := by
  unfold trioGain gapGain extraGain toll target slack
  linarith [gap_entropy,location_entropy,orientation_entropy,log_two_lt_d9]

def claimed (n : ℕ) := (combos n:ℝ) * 0.1143236 + gaps n * 0.0837326

theorem claimed_nonneg (n : ℕ) : 0 ≤ claimed n := by unfold claimed; positivity

theorem estimate {n : ℕ} (hn : 0 < n) :
    0.0446255 ≤ claimed n * (1-2*slack) * (1-2*slack) / raw n := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (show 0 < raw n by unfold raw; positivity))]
  norm_num [raw,claimed,combos,gaps,slack]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem profitable : 0 < 2 * (20 * ent 20 9) / 841 - toll + 441 / 841 * 0.0446255 := by
  unfold toll target
  linarith [opening_entropy,log_two_lt_d9]

end TruthMines.BMC.Corner.Interleave
