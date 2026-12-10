import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_RLRRL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(12, 4), (12, 5), (12, 6)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
