import TruthMines.Frontier
import TruthMines.RepeatedFrameMinimizers.Main

/-!
# Named Questions and Frontier for Transition Exponents of Repeated Orthonormal Bases

This module registers our end-to-end formal resolution of the finite `p`-frame potential transition
rate and strict uniqueness theorems from `experiments/repeated-frame-minimizers/README.md`
(addressing Glazyrin–Park Conjecture 5.1 and Ben-Av et al. Conjecture 3.3 over both `ℝ` and `ℂ`):

* `RepeatedFrameTransitionRateAndUniqueness`: for every fixed dimension `d ≥ 2`, both over `ℝ` and
  over `ℂ`, proves all three parts of the main theorem, the exact optimality interval
  `(0, p_*^𝔽(d, N)]` for `N > 16384 d⁴`, strict uniqueness of balanced repeated orthonormal bases
  for every `0 < p < p_*^𝔽(d, N)`, the field comparison `p_*^ℂ ≤ p_*^ℝ`, and the uniform two-sided
  transition rate `(d - r) / (4 d (d + 1) N) < 2 - p_*^𝔽(d, N) ≤ 32768 d⁴ / N` for `0 < r < d`.
-/

namespace TruthMines.RepeatedFrameMinimizers

/-! ## Settled questions -/

/-- **Two-Sided Transition Rate and Strict Uniqueness for Repeated Orthonormal Bases in `ℝ^d` and
`ℂ^d`** (Glazyrin–Park Conjecture 5.1 / Ben-Av et al. Conjecture 3.3): for every fixed dimension
`d ≥ 2`, does the first loss of optimality `p_*^𝔽(d, N)` of balanced repeated orthonormal bases
for the finite `p`-frame potential approach `2` at rate `Θ(1 / N)` uniformly over nonzero residues
`0 < r < d` over both `ℝ` and `ℂ`, with strict uniqueness (up to common isometry, permutation, and
individual unit scalars) for all `0 < p < p_*^𝔽(d, N)`? Settled affirmatively by
`repeated_frame_minimizers_full`. -/
@[open_question, search_keys "Glazyrin-Park" "Ben-Av" "p-frame potential" "repeated orthonormal basis" "transition exponent"]
def RepeatedFrameTransitionRateAndUniqueness : Prop :=
  RepeatedFrameMinimizersFullStatement

/-- Proof of `RepeatedFrameTransitionRateAndUniqueness` from `repeated_frame_minimizers_full`. -/
theorem repeatedFrameTransitionRateAndUniqueness_proved :
    RepeatedFrameTransitionRateAndUniqueness :=
  repeated_frame_minimizers_full

end TruthMines.RepeatedFrameMinimizers
