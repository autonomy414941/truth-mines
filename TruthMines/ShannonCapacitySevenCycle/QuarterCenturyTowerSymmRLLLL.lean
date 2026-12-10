import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RLLLL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(10, 5), (10, 6), (10, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
