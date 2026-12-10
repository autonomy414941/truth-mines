import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LLRRL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(5, 5), (6, 0), (6, 1), (6, 2), (6, 3)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
