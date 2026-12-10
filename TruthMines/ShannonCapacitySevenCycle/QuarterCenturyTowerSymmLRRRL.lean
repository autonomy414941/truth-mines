import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LRRRL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(9, 7), (9, 8), (9, 9)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
