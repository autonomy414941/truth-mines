module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_59 : checkCompactStep 59 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_60 : checkCompactStep 60 = true := by decide +kernel

theorem regime1_compact_59_2 : checkCompactRange 59 2 = true := by
  simp [checkCompactRange, step_59, step_60]

end TruthMines.Results.AdderFourth.Regime1
