module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_52 : checkCompactStep 52 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_53 : checkCompactStep 53 = true := by decide +kernel

theorem regime1_compact_52_2 : checkCompactRange 52 2 = true := by
  simp [checkCompactRange, step_52, step_53]

end TruthMines.Results.AdderFourth.Regime1
