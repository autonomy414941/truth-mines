import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarticPowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarticPower_symm_Root_ok :
    checkFastSymmBlockBatch 257 quarticPowerSepByA [(0, 0), (1, 0), (1, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
