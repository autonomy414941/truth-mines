module

public import TruthMines.Core.Combinatorics.VanDerWaerden.BitWindows

/-!
# Reading regularly spaced bits of a packed word

Backwards-compatible re-export of stride bit gathering from
`TruthMines.Core.Combinatorics.VanDerWaerden.BitWindows`, together with the stride-2 specialization
`gather`.
-/

@[expose] public section

namespace TruthMines.VanDerWaerden17

export TruthMines.Core.Combinatorics.VanDerWaerden
  (low bit_low stripes gatherStride bit_gatherStride)

/-- Collect the even bits of a word in the first `2^n` positions. -/
def gather (w : Nat) := gatherStride w 1

theorem bit_gather (w n i : Nat) (hi : i < 2 ^ n) :
    (gather w n 1).testBit i = w.testBit (2 * i) :=
  bit_gatherStride w 1 n 1 i hi (by decide)

end TruthMines.VanDerWaerden17
