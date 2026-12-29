module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_85 : checkCompactStep 85 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_86 : checkCompactStep 86 = true := by decide +kernel

theorem regime1_compact_85_2 : checkCompactRange 85 2 = true := by
  simp [checkCompactRange, step_85, step_86]

end TruthMines.Results.AdderFourth.Regime1
