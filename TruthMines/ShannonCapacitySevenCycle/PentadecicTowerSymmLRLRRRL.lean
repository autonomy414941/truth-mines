import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLRRRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(16, 2), (16, 3), (16, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
