import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LLLRR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(3, 3), (4, 0), (4, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
