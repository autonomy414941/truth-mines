module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
theorem regime1_compact_26_2 : checkCompactRange 26 2 = true := by decide +kernel

end TruthMines.Results.AdderFourth.Regime1
