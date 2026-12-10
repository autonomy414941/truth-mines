import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LRRLR_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(9, 4), (9, 5), (9, 6)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
