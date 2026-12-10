import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LLLLR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(2, 0), (2, 1), (2, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
