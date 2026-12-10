import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LRRRR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
