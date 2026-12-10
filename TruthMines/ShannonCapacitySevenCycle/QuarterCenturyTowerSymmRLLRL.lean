import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RLLRL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(11, 0), (11, 1), (11, 2), (11, 3), (11, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
