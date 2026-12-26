module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_70 : checkCompactStep 70 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_71 : checkCompactStep 71 = true := by decide +kernel

theorem regime1_compact_70_2 : checkCompactRange 70 2 = true := by
  simp [checkCompactRange, step_70, step_71]

end TruthMines.Results.AdderFourth.Regime1
