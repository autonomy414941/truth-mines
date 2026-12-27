-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.Basic

/-! # Compatibility vocabulary for the verified averaged monogenic ideal-zeta result

All arithmetic definitions now have a single canonical home in
`TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.Basic`. The existing names and
transparent result statement remain available without a second implementation.
-/

@[expose] public section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

export TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta (
  steinbergCharPoly MonogenicOrder residueCard localIdealCount localReducedIdealCoeff qBinom
  HasIndexIdeal globalIdealCount idealMoebius globalReducedIdealCoeff)

end TruthMines.Results.HigherRankBeyondEndoscopy
