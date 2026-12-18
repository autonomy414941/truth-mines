module

public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# Finite comparison words

Backwards-compatible re-export of finite prefix complexity bounds and padding
extensions from `TruthMines.Core.Combinatorics.Words.SubwordComplexity`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

export TruthMines.Core.Combinatorics.Words (PrefixBound)

namespace PrefixBound
export TruthMines.Core.Combinatorics.Words.PrefixBound (padded extend)
end PrefixBound

end TruthMines.MahlerPeriods.Digits
