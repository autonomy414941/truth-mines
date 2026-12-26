module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_41 : checkCompactStep 41 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_42 : checkCompactStep 42 = true := by decide +kernel

theorem regime1_compact_41_2 : checkCompactRange 41 2 = true := by
  simp [checkCompactRange, step_41, step_42]

end TruthMines.Results.AdderFourth.Regime1
