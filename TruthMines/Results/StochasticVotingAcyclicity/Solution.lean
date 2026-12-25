module

public import TruthMines.Results.StochasticVotingAcyclicity.Statement
import TruthMines.Results.StochasticVotingAcyclicity.Acyclicity

set_option autoImplicit false

namespace TruthMines.Results.StochasticVotingAcyclicity

public theorem chebotarevIvanovaStrictMajorityAcyclicityConjecture_proved :
    Claim.chebotarevIvanovaStrictMajorityAcyclicityConjecture_proved :=
  strictTransition_acyclic

public theorem not_hasDirectedCycle : Claim.not_hasDirectedCycle :=
  not_hasDirectedCycle_aux

end TruthMines.Results.StochasticVotingAcyclicity
