module

public import TruthMines.Core.Distributed.WaitFreeSystems

/-!
# Critical configurations without access quotas

Re-exports quota-free finite-tree binary consensus (`Consensus`), `Fuel`, and existence of a
critical split configuration (`critical`) from `TruthMines.Core.Distributed.WaitFreeSystems`.
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

export Core.Distributed.WaitFreeSystems (Consensus Fuel fuel split_of_both critical)

namespace Fuel
export Core.Distributed.WaitFreeSystems.Fuel (bound step)
end Fuel

end TruthMines.Results.SubConsensus
