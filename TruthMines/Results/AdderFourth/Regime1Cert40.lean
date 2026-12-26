module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_74 : checkCompactStep 74 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_75 : checkCompactStep 75 = true := by decide +kernel

theorem regime1_compact_74_2 : checkCompactRange 74 2 = true := by
  simp [checkCompactRange, step_74, step_75]

end TruthMines.Results.AdderFourth.Regime1
