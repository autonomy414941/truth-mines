import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem midThirtyFiveTower_symm_Root_ok :
    checkFastSymmBlockBatch 386 midThirtyFiveTowerSepByA [(0, 0), (1, 0), (1, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
