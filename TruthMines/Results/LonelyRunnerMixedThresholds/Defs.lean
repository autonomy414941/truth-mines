module

public import TruthMines.Results.LonelyRunnerMixedThresholds.Statement
public import TruthMines.Results.LonelyRunnerSpectralGap.Defs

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

open TruthMines.LonelyRunnerSpectralGap

/-! ### Shared interval-distance and 1D overlap helpers -/

/-- If `x ∈ [m + d, m + 1 - d]` for an integer `m`, then `d ≤ distInt x`. -/
lemma distInt_ge_of_Icc {x d : ℝ} (m : ℤ)
    (hlo : (m : ℝ) + d ≤ x) (hhi : x ≤ (m : ℝ) + 1 - d) :
    d ≤ distInt x := by
  rw [le_distInt_iff_forall_int]
  intro z
  by_cases hzm : z ≤ m
  · have hzf : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzm
    have hdiff : d ≤ x - (z : ℝ) := by linarith
    exact le_trans hdiff (le_abs_self _)
  · have hz1 : m + 1 ≤ z := by omega
    have hzf : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz1
    have hdiff : d ≤ (z : ℝ) - x := by linarith
    rw [← abs_neg, neg_sub]
    exact le_trans hdiff (le_abs_self _)

/-- Length of the 1D interval intersection `[A, B] ∩ [C, D]`. -/
def ovLen (A B C D : ℝ) : ℝ :=
  max 0 (min B D - max A C)

lemma ovLen_nonneg (A B C D : ℝ) : 0 ≤ ovLen A B C D :=
  le_max_left 0 _

end TruthMines.LonelyRunnerMixedThresholds
