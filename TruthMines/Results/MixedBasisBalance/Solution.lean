module

public import TruthMines.Results.MixedBasisBalance.Statement
import TruthMines.Results.MixedBasisBalance.Main

/-!
# Proofs for Simultaneous Hamming Balance in Arbitrary Binary Bases
-/

namespace TruthMines.Results.MixedBasisBalance

public theorem simultaneous_balance : Claim.simultaneous_balance :=
  fun k c hc => simultaneous_balance_proof k c hc

end TruthMines.Results.MixedBasisBalance
