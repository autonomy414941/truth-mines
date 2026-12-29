module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_83 : checkCompactStep 83 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_84 : checkCompactStep 84 = true := by decide +kernel

theorem regime1_compact_83_2 : checkCompactRange 83 2 = true := by
  simp [checkCompactRange, step_83, step_84]

end TruthMines.Results.AdderFourth.Regime1
