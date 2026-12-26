module

public import TruthMines.Results.TwoShot.Valence

/-!
# A common object at the split

Re-exports atomic call target/commutativity classification and critical-split common-location
lemmas from `TruthMines.Core.Distributed.SharedMemory`.
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

namespace Call
export Core.Distributed.SharedMemory.Call (target genuine Wipes Comm classify)
end Call

namespace Config.Split
export Core.Distributed.SharedMemory.Config.Split (same location)
end Config.Split

end TruthMines.Results.TwoShot
