module

public import TruthMines.Results.SubConsensus.Depth
public import TruthMines.Results.SubConsensus.Critical

/-!
# Compiling the reachable part of an arbitrary binary protocol

Re-exports uniform-cutoff tree compilation of unrestricted binary consensus systems from
`TruthMines.Core.Distributed.WaitFreeSystems`.
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus.System

export Core.Distributed.WaitFreeSystems.System (cut short compiled Matches)

namespace Matches
export Core.Distributed.WaitFreeSystems.System.Matches (view step)
end Matches

namespace Solves
export Core.Distributed.WaitFreeSystems.System.Solves (compile)
end Solves

end TruthMines.Results.SubConsensus.System
