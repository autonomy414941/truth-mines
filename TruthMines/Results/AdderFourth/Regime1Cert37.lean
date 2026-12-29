module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_68 : checkCompactStep 68 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_69 : checkCompactStep 69 = true := by decide +kernel

theorem regime1_compact_68_2 : checkCompactRange 68 2 = true := by
  simp [checkCompactRange, step_68, step_69]

end TruthMines.Results.AdderFourth.Regime1
