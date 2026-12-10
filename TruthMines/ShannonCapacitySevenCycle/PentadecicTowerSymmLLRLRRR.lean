import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRLRRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(11, 3), (11, 4), (11, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
