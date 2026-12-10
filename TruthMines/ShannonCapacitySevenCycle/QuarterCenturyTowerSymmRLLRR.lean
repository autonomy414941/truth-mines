import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RLLRR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(11, 5), (11, 6), (11, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
