-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module
public import TruthMines.Core.NumberTheory.ABC.ScaleBounds

/-!
# Comparing powers at the master scale
-/

public section
namespace TruthMines.Core.NumberTheory.ABC
namespace Scale

theorem mul_power_le (σ : Scale) {c : ℝ} {a b : ℕ} (hc : c ≤ 10 ^ 10) (hab : a < b) :
    c * σ.S ^ a ≤ σ.S ^ b := by
  calc
    _ ≤ σ.S * σ.S ^ a := mul_le_mul_of_nonneg_right (hc.trans σ.hS)
      (pow_nonneg σ.S_pos.le _)
    _ = σ.S ^ (a+1) := by rw [pow_succ']
    _ ≤ σ.S ^ b := pow_le_pow_right₀ σ.S_gt_one.le hab

end Scale
end TruthMines.Core.NumberTheory.ABC
