import TruthMines.Frontier
import TruthMines.RepeatedFrameMinimizers.Main

/-!
# Named Questions and Frontier for Transition Exponents of Repeated Orthonormal Bases

This module registers our end-to-end formal resolution of the finite `p`-frame potential transition
rate and strict uniqueness theorems from `experiments/repeated-frame-minimizers/README.md`
(toward Glazyrin–Park Conjecture 5.1 and Ben-Av et al. Conjecture 3.3 over both `ℝ` and `ℂ`):

* `RepeatedFrameTransitionRateAndUniqueness`: for every fixed dimension `d ≥ 2`, both over `ℝ` and
  over `ℂ`, establishes the `p_*^𝔽(d, N) → 2` limit with uniform two-sided `Θ(1 / N)` transition
  rate `(d - r) / (4 d (d + 1) N) < 2 - p_*^𝔽(d, N) ≤ 32768 d⁴ / N` over all nonzero residues
  `0 < r < d` for `N > 16384 d⁴`, exact optimality interval `(0, p_*^𝔽(d, N)]` (with `p_*^𝔽 = 2`
  when `d ∣ N`), strict uniqueness of balanced repeated orthonormal bases for every
  `0 < p < p_*^𝔽(d, N)`, and the field comparison `p_*^ℂ ≤ p_*^ℝ`.

Scope note (matching `experiments/repeated-frame-minimizers/sources.md`): whether the exact
threshold depends only on the quotient `N / d` (the quotient-only part of Glazyrin–Park
Conjecture 5.1) and monotonicity of `p_*^𝔽(d, N)` in `N` (the monotonicity part of Ben-Av et al.
Conjecture 3.3) remain open.
-/

namespace TruthMines.RepeatedFrameMinimizers

/-! ## Settled questions -/

/-- **Two-Sided Transition Rate and Strict Uniqueness for Repeated Orthonormal Bases in `ℝ^d` and
`ℂ^d`** (toward Glazyrin–Park Conjecture 5.1 and Ben-Av et al. Conjecture 3.3): for every fixed
dimension `d ≥ 2`, does the first loss of optimality `p_*^𝔽(d, N)` of balanced repeated orthonormal
bases for the finite `p`-frame potential converge to `2` at a uniform two-sided rate `Θ(1 / N)`
over all nonzero residues `0 < r < d` over both `ℝ` and `ℂ`, with exact optimality interval
`(0, p_*^𝔽(d, N)]`, strict uniqueness (up to common isometry, permutation, and individual unit
scalars) for all `0 < p < p_*^𝔽(d, N)`, and `p_*^ℂ(d, N) ≤ p_*^ℝ(d, N)`? Settled affirmatively by
`repeated_frame_minimizers_full` (quotient-only dependence in Glazyrin–Park Conjecture 5.1 and
monotonicity in `N` in Ben-Av et al. Conjecture 3.3 remain open). -/
@[open_question, search_keys "Glazyrin-Park" "Ben-Av" "p-frame potential" "repeated orthonormal basis" "transition exponent"]
def RepeatedFrameTransitionRateAndUniqueness : Prop :=
  RepeatedFrameMinimizersFullStatement

/-- Proof of `RepeatedFrameTransitionRateAndUniqueness` from `repeated_frame_minimizers_full`. -/
theorem repeatedFrameTransitionRateAndUniqueness_proved :
    RepeatedFrameTransitionRateAndUniqueness :=
  repeated_frame_minimizers_full

end TruthMines.RepeatedFrameMinimizers
