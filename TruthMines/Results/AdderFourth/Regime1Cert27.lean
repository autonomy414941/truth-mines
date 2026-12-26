module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_50 : checkCompactStep 50 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_51 : checkCompactStep 51 = true := by decide +kernel

theorem regime1_compact_50_2 : checkCompactRange 50 2 = true := by
  simp [checkCompactRange, step_50, step_51]

end TruthMines.Results.AdderFourth.Regime1
