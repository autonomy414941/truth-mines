module

public import TruthMines.Results.MahlerPeriods.MarkedWords

/-!
# Reading a gap from one transition

Backwards-compatible re-export of deterministic forced gap determination from
`TruthMines.Core.Combinatorics.Words.RauzyMarking`.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits.Marking

export TruthMines.Core.Combinatorics.Words.Marking
  (gap_word tagRel tagLinks tagRel_sub forced_table)

end TruthMines.MahlerPeriods.Digits.Marking
