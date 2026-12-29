module

public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# Automatic digit sequences

Backwards-compatible re-export of finite `q`-kernel automatic sequences and
their linear subword complexity bounds from
`TruthMines.Core.Combinatorics.Words.SubwordComplexity`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

export TruthMines.Core.Combinatorics.Words (kernel IsAutomatic)

namespace IsAutomatic
export TruthMines.Core.Combinatorics.Words.IsAutomatic (finite_range words_le linearBound)
end IsAutomatic

end TruthMines.MahlerPeriods.Digits
