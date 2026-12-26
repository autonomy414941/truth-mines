module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_79 : checkCompactStep 79 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_80 : checkCompactStep 80 = true := by decide +kernel

theorem regime1_compact_79_2 : checkCompactRange 79 2 = true := by
  simp [checkCompactRange, step_79, step_80]

end TruthMines.Results.AdderFourth.Regime1
