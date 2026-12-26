module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_63 : checkCompactStep 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_64 : checkCompactStep 64 = true := by decide +kernel

theorem regime1_compact_63_2 : checkCompactRange 63 2 = true := by
  simp [checkCompactRange, step_63, step_64]

end TruthMines.Results.AdderFourth.Regime1
