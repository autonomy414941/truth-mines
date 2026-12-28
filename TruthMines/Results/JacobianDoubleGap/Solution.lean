module

public import TruthMines.Results.JacobianDoubleGap.Statement
import TruthMines.Results.JacobianDoubleGap.Main

/-!
# Proofs for Total Degrees Just Above a Ratio of Two
-/

set_option autoImplicit false

namespace TruthMines.Results.JacobianDoubleGap

/-- If the second degree is just above twice the first, the remainder
divides the first degree and the quotient has a small prime factor. -/
public theorem small_remainder : Claim.small_remainder :=
  fun ht hgap hp hq h =>
    TruthMines.JacobianDoubleGap.small_remainder ht hgap hp hq h

end TruthMines.Results.JacobianDoubleGap
