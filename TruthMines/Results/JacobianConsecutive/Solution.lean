module

public import TruthMines.Results.JacobianConsecutive.Statement
import TruthMines.Results.JacobianConsecutive.Main

/-!
# Proofs for Small Prime Divisors for Consecutive Reduced Degrees of Plane Keller Pairs
-/

set_option autoImplicit false

namespace TruthMines.Results.JacobianConsecutive

/-- In the consecutive case with the smaller multiplier larger than the gap,
that multiplier must have a prime divisor at most half the gap. -/
public theorem exclude_consecutive : Claim.exclude_consecutive :=
  fun hg hlt hp hq h =>
    TruthMines.JacobianConsecutive.exclude_consecutive hg hlt hp hq h

end TruthMines.Results.JacobianConsecutive
