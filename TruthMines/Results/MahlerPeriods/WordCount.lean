module

public import TruthMines.Results.MahlerPeriods.DigitBlocks

/-!
# Counting branching words

Backwards-compatible re-export of subword complexity and branching word bounds from
`TruthMines.Core.Combinatorics.Words.SubwordComplexity`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

export TruthMines.Core.Combinatorics.Words
  (finite_digits finite_blocks words complexity block_mono block_succ append_digit
    branches branches_subset count_branches words_mono few_branches)

end TruthMines.MahlerPeriods.Digits
