module

public import TruthMines.Results.FivePorts.Keeper
public import TruthMines.Results.FivePorts.Replies
public import TruthMines.Core.Distributed.LinearizableObjects

/-!
# One instance, three local scripts and two collects
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type}

def Phase.retired : Phase D → Prop
  | .start | .work => False
  | _ => True

abbrev W (s : Setup P V) (D : Type) := World Actor (s.kit (D := D)) (PC D)

end TruthMines.Results.FivePorts
