module

public import TruthMines.Results.TwoShot.Consensus

/-!
# Finite interleavings and exact local traces

Re-exports execution tapes and finite-run trace lemmas from
`TruthMines.Core.Distributed.SharedMemory`.
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

export Core.Distributed.SharedMemory (Tape)

namespace Tape
export Core.Distributed.SharedMemory.Tape (mk len mem evt At Quiet answer Did)
namespace Did
export Core.Distributed.SharedMemory.Tape.Did (le step ret split descend)
end Did
end Tape

namespace Config
export Core.Distributed.SharedMemory.Config (Finished finish bound_run event run_succ tape did)
end Config

end TruthMines.Results.TwoShot
