import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RLLLR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(10, 8), (10, 9), (10, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
