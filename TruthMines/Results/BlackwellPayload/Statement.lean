module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions

/-!
# Statement: A cubic lower bound for symmetric zero-error feedback capacity

Specification for `cubic_lower` and `zero_error_lower`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BlackwellPayload

open Real TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- Every rate strictly below log₂ α is available with fixed-length
zero-error feedback, where α is the positive root of α³=α+2. -/
def Claim.cubic_lower : Prop :=
  let x := exp (zeroErrorCapacity * log 2)
  x + 2 ≤ x^3

def Claim.zero_error_lower : Prop := 0.60538 ≤ zeroErrorCapacity

end TruthMines.Results.BlackwellPayload
