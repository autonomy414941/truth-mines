module

public import TruthMines.Results.MahlerPeriods.WordCount
public import TruthMines.Core.Combinatorics.Words.RauzyMarking

/-!
# Marking the words that allow a choice of successor

Backwards-compatible re-export of Rauzy branching markings from
`TruthMines.Core.Combinatorics.Words.RauzyMarking`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

export TruthMines.Core.Combinatorics.Words (Marking marking)

namespace Marking
export TruthMines.Core.Combinatorics.Words.Marking
  (mark tag returns same read forced mk Gap split propagate gap_bound)
end Marking

end TruthMines.MahlerPeriods.Digits
