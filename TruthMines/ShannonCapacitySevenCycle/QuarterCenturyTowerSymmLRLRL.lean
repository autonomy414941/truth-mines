import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LRLRL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
