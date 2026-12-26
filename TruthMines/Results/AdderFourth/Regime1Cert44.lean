module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_81 : checkCompactStep 81 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_82 : checkCompactStep 82 = true := by decide +kernel

theorem regime1_compact_81_2 : checkCompactRange 81 2 = true := by
  simp [checkCompactRange, step_81, step_82]

end TruthMines.Results.AdderFourth.Regime1
