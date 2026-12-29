module

public import TruthMines.Results.OddTensorRank.Statement
import TruthMines.Results.OddTensorRank.Main
import TruthMines.Results.OddTensorRank.OddSpecialization

namespace TruthMines.Results.OddTensorRank

public theorem asymptoticRank_le : Claim.asymptoticRank_le :=
  TruthMines.OddTensorRank.asymptoticRank_le

public theorem uniform : Claim.uniform :=
  TruthMines.OddTensorRank.uniform

public theorem rectangular : Claim.rectangular :=
  TruthMines.OddTensorRank.rectangular

public theorem odd_expansion : Claim.odd_expansion :=
  TruthMines.OddTensorRank.odd_expansion

end TruthMines.Results.OddTensorRank
