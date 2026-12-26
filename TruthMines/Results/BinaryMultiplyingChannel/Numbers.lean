module

public import TruthMines.Results.BinaryMultiplyingChannel.Synthesis
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncated logarithm lower bounds for binary entropy

Work with actual symbol counts. All rounding in the entropy calculation
is downwards, by truncating series of nonnegative terms.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Real Filter

def partialLog (x : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (2 : ℝ) * (1 / (2 * k + 1)) * (x / (x + 2)) ^ (2 * k + 1)

private theorem partial_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    partialLog (b / a) n ≤ log (a + b) - log a := by
  have hh := hasSum_log_one_add (div_nonneg hb.le ha.le)
  rw [← log_div (by positivity) ha.ne', add_div, div_self ha.ne', ← hh.tsum_eq]
  exact hh.summable.sum_le_tsum (range n) (by intros; positivity)

theorem ent_lower {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (hl : c ≤ a * partialLog (b / a) n + b * partialLog (a / b) n) :
    c ≤ ent a b := by
  refine hl.trans (add_le_add (mul_le_mul_of_nonneg_left (partial_le ha hb _) ha.le) ?_)
  rw [add_comm a b]
  exact mul_le_mul_of_nonneg_left (partial_le hb ha _) hb.le

end TruthMines.BMC
