import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LLRRR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(6, 4), (6, 5), (6, 6)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
