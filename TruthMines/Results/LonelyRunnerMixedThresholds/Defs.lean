module

public import TruthMines.Results.LonelyRunnerMixedThresholds.Statement
set_option autoImplicit false

/-!
# Mixed Loneliness Parameter Spaces

Core definitions and shared interval helpers for the Mixed Lonely Runner Conjecture (`MLRC(d)`),
the `k`-dimensional mixed loneliness parameter space (`MLPS_k`), and its coordinatewise upper
boundary, following Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*,
`arXiv:2605.27941v1` (May 2026), Section 2.1 and Section 5.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerMixedThresholds



/-! ### Shared interval-distance and 1D overlap helpers -/

/-- Length of the 1D interval intersection `[A, B] ∩ [C, D]`. -/
def ovLen (A B C D : ℝ) : ℝ :=
  max 0 (min B D - max A C)

lemma ovLen_nonneg (A B C D : ℝ) : 0 ≤ ovLen A B C D :=
  le_max_left 0 _

end TruthMines.LonelyRunnerMixedThresholds
