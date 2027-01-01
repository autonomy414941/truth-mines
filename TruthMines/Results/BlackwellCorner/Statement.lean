module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statement: Feedback gain near a one-way corner of Blackwell's binary multiplying channel

Specification for `corner_lower` using the shared Core operational `Rates` predicate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BlackwellCorner

open Real TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner

/-- At reverse rate 1−d in bits, a coefficient arbitrarily close to
1/8 in nats (1/(8 log 2) in bits) is achievable for all small d. -/
def Claim.corner_lower : Prop :=
  ∀ {c : ℝ}, c < 1/8 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d < δ →
      Rates (binEntropy d / 2 + c * d * √d) ((1-d)*log 2) 1

end TruthMines.Results.BlackwellCorner
