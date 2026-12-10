import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RLRLL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(11, 8), (11, 9), (11, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
