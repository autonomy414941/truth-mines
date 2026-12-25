module

public import TruthMines.Results.BitConsensus.Statement
import TruthMines.Results.BitConsensus.Progress
import TruthMines.Results.BitConsensus.Safety

namespace TruthMines.Results.BitConsensus

public theorem upper : Claim.upper :=
  fun n hn =>
    let hk : 0 < n - 1 := by omega
    ⟨Local (n - 1), protocol hk, safe hk, obstructionFree hk⟩

end TruthMines.Results.BitConsensus
