import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TriplePowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem triplePower_symm_Root_ok :
    checkFastSymmBlockBatch 479 triplePowerSepByA [(0, 0), (1, 0), (1, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
