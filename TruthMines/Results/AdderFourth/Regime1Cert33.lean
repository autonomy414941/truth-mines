module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_61 : checkCompactStep 61 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_62 : checkCompactStep 62 = true := by decide +kernel

theorem regime1_compact_61_2 : checkCompactRange 61 2 = true := by
  simp [checkCompactRange, step_61, step_62]

end TruthMines.Results.AdderFourth.Regime1
