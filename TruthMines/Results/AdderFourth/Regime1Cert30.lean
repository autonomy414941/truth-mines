module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_55 : checkCompactStep 55 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_56 : checkCompactStep 56 = true := by decide +kernel

theorem regime1_compact_55_2 : checkCompactRange 55 2 = true := by
  simp [checkCompactRange, step_55, step_56]

end TruthMines.Results.AdderFourth.Regime1
