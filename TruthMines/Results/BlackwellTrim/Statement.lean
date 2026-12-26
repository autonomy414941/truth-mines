module

public import TruthMines.Results.BlackwellPerfect.Statement

/-!
# Statement: Early disclosure on Blackwell's binary multiplying channel

Specification for `early_disclosure_lower` and `zero_error_lower`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BlackwellTrim

open Real TruthMines.BMC

/-- Fixed-length, zero-error exchange with noiseless feedback.
The cubic is increasing for x at least one. -/
def Claim.early_disclosure_lower : Prop :=
  let x := exp (zeroErrorCapacity * log 2)
  3*x ≤ x^3 + 1

def Claim.zero_error_lower : Prop := 0.6154999 ≤ zeroErrorCapacity

end TruthMines.Results.BlackwellTrim
