import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLRLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(15, 6), (15, 7), (15, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
