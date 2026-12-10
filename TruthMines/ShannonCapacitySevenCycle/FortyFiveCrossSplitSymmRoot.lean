import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.FortyFiveCrossSplitData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveCrossSplit_symm_Root_ok :
    checkFastSymmBlockBatch 64 fortyFiveCrossSplitSepByA [(0, 0)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
