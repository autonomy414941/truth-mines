import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LLLLL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(0, 0), (1, 0), (1, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
