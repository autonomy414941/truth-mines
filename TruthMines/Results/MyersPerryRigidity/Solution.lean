module

public import TruthMines.Results.MyersPerryRigidity.Statement
import TruthMines.Results.MyersPerryRigidity.NormalReduction
import TruthMines.Results.MyersPerryRigidity.ReferenceWitness

namespace TruthMines.Results.MyersPerryRigidity

/-- Every sufficiently close smooth stationary vacuum exterior with the
prescribed null boundary carries an effective circle of isometries
commuting with time translations. -/
public theorem smoothRigidity : Claim.smoothRigidity :=
  rigidity_of_normalJets normalJets

end TruthMines.Results.MyersPerryRigidity
