module

public import TruthMines.Results.CycleAgreement.Statement
import TruthMines.Results.CycleAgreement.Diagonal

namespace TruthMines.Results.CycleAgreement

public theorem diagonal : Claim.diagonal :=
  fun k hk V => diagonal_proof k hk V

end TruthMines.Results.CycleAgreement
