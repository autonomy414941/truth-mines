import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRRLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(18, 3), (18, 4), (18, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
