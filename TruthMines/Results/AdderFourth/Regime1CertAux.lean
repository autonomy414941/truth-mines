module

public import TruthMines.Results.AdderFourth.Regime1Tail

/-!
# Auxiliary `LDLᵀ` and tail certificate shard for `AdderFourth.Regime1`
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth.Regime1

set_option maxRecDepth 16000 in
theorem regime1_ldl_0 : checkLDLRange 0 220 = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem regime1_ldl_220 : checkLDLRange 220 220 = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem regime1_ldl_440 : checkLDLRange 440 220 = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem regime1_ldl_660 : checkLDLRange 660 220 = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem regime1_tail_0 : checkTailRange 0 44 = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem regime1_tail_44 : checkTailRange 44 44 = true := by decide +kernel

end TruthMines.Results.AdderFourth.Regime1
