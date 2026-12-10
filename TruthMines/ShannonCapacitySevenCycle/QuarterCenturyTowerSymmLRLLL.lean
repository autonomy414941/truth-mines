import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LRLLL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
