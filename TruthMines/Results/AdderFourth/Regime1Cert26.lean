module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_48 : checkCompactStep 48 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_49 : checkCompactStep 49 = true := by decide +kernel

theorem regime1_compact_48_2 : checkCompactRange 48 2 = true := by
  simp [checkCompactRange, step_48, step_49]

end TruthMines.Results.AdderFourth.Regime1
