module

public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# Consecutive digits and fractional parts

Backwards-compatible re-export of radix-`b` digit blocks from
`TruthMines.Core.Combinatorics.Words.SubwordComplexity`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

export TruthMines.Core.Combinatorics.Words
  (block pref tail code digit tail_bounds tail_eq code_eq code_bounds code_of_block tail_close)

end TruthMines.MahlerPeriods.Digits
