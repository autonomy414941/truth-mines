module

public import TruthMines.Results.NonOverlappingCodes.Statement

/-!
# Open Frontier Questions for Non-Overlapping Codes

Retains the two open frontier questions on non-overlapping codes beyond the six settled claims
proved in `TruthMines.Results.NonOverlappingCodes.Solution`.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes

/-- **Exact Maximum Size of a Binary Non-Overlapping Code of Length `30`**:
Stanovnik, Moškon, and Mraz (2024) determined `S_n(2)` exactly for all `n ≤ 29` and constructed
a length-`30` binary non-overlapping code of size `7,555,935` (`7,555,935 ≤ S_{30}(2) ≤ 10,887,222`).
Whether `S_{30}(2) = 7,555,935` holds remains open. -/
def BinaryNonOverlapping30ExactQuestion : Prop :=
  maxNonOverlappingCard 2 30 = 7555935

/-- **Existence of the Scaled Asymptotic Density of Binary Non-Overlapping Codes**
(Blackburn, `arXiv:2611.21913`): whether `lim_{n → ∞} n · 2^{-n} · S_n(2)` converges to a
definite real constant `c`. -/
def BinaryNonOverlappingScaledLimitQuestion : Prop :=
  ∃ c : ℝ, Filter.Tendsto
    (fun n : ℕ => (n : ℝ) * (maxNonOverlappingCard 2 n : ℝ) / (2 : ℝ) ^ n)
    Filter.atTop (nhds c)

end TruthMines.NonOverlappingCodes
