module

public import TruthMines.Results.RepeatChannel.Statement
import TruthMines.Results.RepeatChannel.Main

/-!
# Proofs for sharp large-alphabet synchronization loss for iid repeat channels
-/

namespace TruthMines.Results.RepeatChannel

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words

/-- At fixed copy law the coefficient of log log q / q is universal. -/
public theorem capacity_expansion : Claim.capacity_expansion :=
  capacity_expansion_proof

/-- Specialization of `Claim.capacity_expansion` to Poisson repetition. -/
public theorem poisson_expansion : Claim.poisson_expansion :=
  poisson_expansion_proof

end TruthMines.Results.RepeatChannel
