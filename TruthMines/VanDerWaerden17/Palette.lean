module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette

/-!
# Palette inflation for arithmetic progressions

Backwards-compatible re-export of interval palette inflation
(`TruthMines.Core.Combinatorics.VanDerWaerden.Palette`), following Kim, arXiv:2610.32000,
Theorem 2.1.
-/

@[expose] public section

namespace TruthMines.VanDerWaerden17

export TruthMines.Core.Combinatorics.VanDerWaerden (Avoids Forces Polychromatic)

namespace Avoids
export TruthMines.Core.Combinatorics.VanDerWaerden.Avoids (lt_of_forces)
end Avoids

namespace Polychromatic
export TruthMines.Core.Combinatorics.VanDerWaerden.Polychromatic (mono inflate)
end Polychromatic

end TruthMines.VanDerWaerden17
