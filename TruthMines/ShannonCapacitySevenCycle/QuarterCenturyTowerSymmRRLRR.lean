import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RRLRR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(13, 8), (13, 9), (13, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
