/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.LowerCompact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # The ordinary supremum norm on even periodic Hölder spaces -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped ContDiff NNReal Topology BoundedContinuousFunction

namespace TruthMines.Core.Analysis.HolderSpaces

variable {m : ℕ} {α : ℝ≥0}

/-- The ordinary supremum norm of the underlying function, expressed
using its zeroth genuine derivative jet. -/
def EvenPeriodic2.uniformNorm (u : EvenPeriodic2 m α) : ℝ := ‖u.val.val.1 0‖

theorem EvenPeriodic2.uniformNorm_nonneg (u : EvenPeriodic2 m α) : 0 ≤ u.uniformNorm :=
  norm_nonneg (u.val.val.1 0)

theorem EvenPeriodic2.norm_apply_le_uniformNorm (u : EvenPeriodic2 m α) (x : ℝ × ℝ) :
    ‖u x‖ ≤ u.uniformNorm := by
  have h := BoundedContinuousFunction.norm_coe_le_norm (u.val.val.1 0) x
  rw [← u.val.iteratedFDeriv_eq_jet] at h
  change ‖iteratedFDeriv ℝ 0 (u.val : ℝ × ℝ → ℝ) x‖ ≤ _ at h
  rw [norm_iteratedFDeriv_zero] at h
  exact h

end TruthMines.Core.Analysis.HolderSpaces
end
