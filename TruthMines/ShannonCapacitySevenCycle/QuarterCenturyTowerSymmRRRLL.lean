import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RRRLL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(13, 11), (13, 12), (13, 13)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
