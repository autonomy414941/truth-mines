module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_72 : checkCompactStep 72 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_73 : checkCompactStep 73 = true := by decide +kernel

theorem regime1_compact_72_2 : checkCompactRange 72 2 = true := by
  simp [checkCompactRange, step_72, step_73]

end TruthMines.Results.AdderFourth.Regime1
