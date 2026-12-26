module

public import TruthMines.Results.SubConsensus.Statement

/-!
# An actual execution bound from finite branching

Re-exports active-step depth bounds on wait-free shared-memory transition systems from
`TruthMines.Core.Distributed.WaitFreeSystems`.
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus.System

export Core.Distributed.WaitFreeSystems.System (Depth)

namespace Depth
export Core.Distributed.WaitFreeSystems.System.Depth (next)
end Depth

namespace WaitFree
export Core.Distributed.WaitFreeSystems.System.WaitFree (depth)
end WaitFree

end TruthMines.Results.SubConsensus.System
