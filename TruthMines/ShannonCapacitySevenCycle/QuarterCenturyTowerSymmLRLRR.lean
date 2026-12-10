import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LRLRR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(8, 5), (8, 6), (8, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
