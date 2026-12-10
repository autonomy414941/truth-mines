import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LRLLR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(7, 5), (7, 6), (7, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
