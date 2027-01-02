module

public import TruthMines.Probability.EwensInvariantSets.Statement
import TruthMines.Probability.EwensInvariantSets.Proof.Oscillation

namespace TruthMines.Probability.EwensInvariantSets

public theorem exceptional_finite : Claim.exceptional_finite := exceptional_finite_proof

public theorem exceptional_countable : Claim.exceptional_countable := exceptional_countable_proof

end TruthMines.Probability.EwensInvariantSets
