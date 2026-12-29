module

public import TruthMines.Results.ParityPolicy.Statement
import TruthMines.Results.ParityPolicy.Bound

set_option autoImplicit false

namespace TruthMines.Results.ParityPolicy

public theorem build_work : Claim.build_work :=
  TruthMines.ParityPolicy.build_work

public theorem deterministic_policy : Claim.deterministic_policy :=
  TruthMines.ParityPolicy.deterministic_policy

end TruthMines.Results.ParityPolicy
