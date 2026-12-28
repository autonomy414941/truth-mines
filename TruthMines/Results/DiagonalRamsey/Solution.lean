module

public import TruthMines.Results.DiagonalRamsey.Statement
import TruthMines.Results.DiagonalRamsey.Certificate

/-!
# Proof of the diagonal Ramsey exponential upper bound `(623 / 200)^k`
-/

namespace TruthMines.Results.DiagonalRamsey

public theorem diagonal_ramsey : Claim.diagonal_ramsey :=
  diagonal_ramsey_proof

end TruthMines.Results.DiagonalRamsey
