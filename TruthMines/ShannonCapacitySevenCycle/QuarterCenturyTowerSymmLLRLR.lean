import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LLRLR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
