module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_66 : checkCompactStep 66 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_67 : checkCompactStep 67 = true := by decide +kernel

theorem regime1_compact_66_2 : checkCompactRange 66 2 = true := by
  simp [checkCompactRange, step_66, step_67]

end TruthMines.Results.AdderFourth.Regime1
