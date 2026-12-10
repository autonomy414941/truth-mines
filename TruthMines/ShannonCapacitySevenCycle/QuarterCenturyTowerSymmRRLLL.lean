import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RRLLL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(12, 10), (12, 11), (12, 12)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
