import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridgeSplit_symm_Root_ok :
    checkFastSymmBlockBatch 76 fortyFiveBridgeSplitSepByA [(0, 0)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
