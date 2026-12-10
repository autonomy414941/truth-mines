import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_LRRLL_ok :
    checkFastSymmBlockBatch 3571 quarterCenturyTowerSepByA [(8, 8), (9, 0), (9, 1), (9, 2), (9, 3)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
