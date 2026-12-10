import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RLRLR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(11, 11), (12, 0), (12, 1), (12, 2), (12, 3)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
