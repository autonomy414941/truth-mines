module

public import TruthMines.Results.BernoulliEndpoint.Statement
import TruthMines.Results.BernoulliEndpoint.Endpoint

/-!
# Solutions for the Dimension-Free Order-Zero to Min-Entropy Endpoint Bound
-/

namespace TruthMines.Results.BernoulliEndpoint

public theorem support_minEntropy : Claim.support_minEntropy :=
  fun {_} _ ps {_} hd hu hf => support_minEntropy_proof ps hd hu hf

public theorem endpoint_log : Claim.endpoint_log :=
  fun {_} {_} _ _ s w t hf => endpoint_log_proof s w t hf

public theorem endpoint : Claim.endpoint :=
  fun {_} {_} _ _ s w t => endpoint_proof s w t

end TruthMines.Results.BernoulliEndpoint
