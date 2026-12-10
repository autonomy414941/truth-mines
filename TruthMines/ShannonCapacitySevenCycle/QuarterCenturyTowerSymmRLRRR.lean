import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RLRRR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(12, 7), (12, 8), (12, 9)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
