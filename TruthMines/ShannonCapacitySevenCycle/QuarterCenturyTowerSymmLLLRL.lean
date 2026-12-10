import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LLLRL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(3, 0), (3, 1), (3, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
