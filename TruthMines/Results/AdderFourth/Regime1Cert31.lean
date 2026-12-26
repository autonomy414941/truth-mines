module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_57 : checkCompactStep 57 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_58 : checkCompactStep 58 = true := by decide +kernel

theorem regime1_compact_57_2 : checkCompactRange 57 2 = true := by
  simp [checkCompactRange, step_57, step_58]

end TruthMines.Results.AdderFourth.Regime1
