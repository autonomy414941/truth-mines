module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_44 : checkCompactStep 44 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_45 : checkCompactStep 45 = true := by decide +kernel

theorem regime1_compact_44_2 : checkCompactRange 44 2 = true := by
  simp [checkCompactRange, step_44, step_45]

end TruthMines.Results.AdderFourth.Regime1
