import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RRLRL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(13, 5), (13, 6), (13, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
