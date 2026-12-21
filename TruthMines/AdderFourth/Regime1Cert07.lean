module

public import TruthMines.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.AdderFourth.Regime1

set_option maxRecDepth 16000 in
theorem regime1_compact_13_2 : checkCompactRange 13 2 = true := by decide +kernel

end TruthMines.AdderFourth.Regime1
