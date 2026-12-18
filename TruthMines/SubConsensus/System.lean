module

public import TruthMines.Core.Distributed.WaitFreeSystems

/-!
# Unrestricted state machines and wait-freedom on infinite schedules

Re-exports unrestricted shared-memory transition systems and wait-free consensus specifications from
`TruthMines.Core.Distributed.WaitFreeSystems`, together with `System.SolvesTwo`.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.WaitFreeSystems.System

open TruthMines.Core.Distributed.SharedMemory

/-- Wait-free, helper-free two-set agreement on an unrestricted shared-memory transition system. -/
structure SolvesTwo {P S D : Type} {K : Kit} (M : System P K S D) : Prop where
  live : M.WaitFree
  ordinary : M.Ordinary
  valid : M.Valid
  agree : M.Two

end TruthMines.Core.Distributed.WaitFreeSystems.System

namespace TruthMines.SubConsensus

export Core.Distributed.WaitFreeSystems (Instruction System World)

namespace System
export Core.Distributed.WaitFreeSystems.System
  (init step run Decided Active WaitFree Valid Agrees Two Ordinary Narrow Solves SolvesTwo
   stopped other keep waitFree_of_measure)
end System

end TruthMines.SubConsensus
