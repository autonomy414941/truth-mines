module

public import TruthMines.VanDerWaerden17.Gather

/-!
# Simultaneous checks for cyclic windows

Backwards-compatible re-export of packed cyclic-window definitions and soundness theorems from
`TruthMines.Core.Combinatorics.VanDerWaerden.BitWindows`.
-/

@[expose] public section

namespace TruthMines.VanDerWaerden17

export TruthMines.Core.Combinatorics.VanDerWaerden
  (allBelow allBelow_spec allBelow_succ copies bit_copies twice bit_twice pullback bit_pullback
   stepHits stepHits_spec hits unique_of_disjoint check Windows check_sound)

end TruthMines.VanDerWaerden17
