module

public import TruthMines.Results.AdderFourth.Regime1Compact

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
private theorem step_77 : checkCompactStep 77 = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem step_78 : checkCompactStep 78 = true := by decide +kernel

theorem regime1_compact_77_2 : checkCompactRange 77 2 = true := by
  simp [checkCompactRange, step_77, step_78]

end TruthMines.Results.AdderFourth.Regime1
