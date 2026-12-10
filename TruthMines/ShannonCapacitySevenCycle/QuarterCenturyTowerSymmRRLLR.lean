import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RRLLR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(13, 0), (13, 1), (13, 2), (13, 3), (13, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
