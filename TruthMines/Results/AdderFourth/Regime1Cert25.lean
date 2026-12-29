module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_46 : checkCompactStep 46 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_47 : checkCompactStep 47 = true := by decide +kernel

theorem regime1_compact_46_2 : checkCompactRange 46 2 = true := by
  simp [checkCompactRange, step_46, step_47]

end TruthMines.Results.AdderFourth.Regime1
