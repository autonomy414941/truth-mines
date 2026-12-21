module

public import TruthMines.VanDerWaerden17.Palette

/-!
# The least forcing length

Backwards-compatible re-export of the van der Waerden forcing threshold `W(r, k)` and palette
inflation bounds from `TruthMines.Core.Combinatorics.VanDerWaerden.Palette`.
-/

@[expose] public section

namespace TruthMines.VanDerWaerden17

export TruthMines.Core.Combinatorics.VanDerWaerden (exists_forcing_length W forces_W lt_W_iff)

namespace Polychromatic
export TruthMines.Core.Combinatorics.VanDerWaerden.Polychromatic
  (mul_lt_W_of_avoids mul_lt_W cubic_pair_lt_W)
end Polychromatic

end TruthMines.VanDerWaerden17
