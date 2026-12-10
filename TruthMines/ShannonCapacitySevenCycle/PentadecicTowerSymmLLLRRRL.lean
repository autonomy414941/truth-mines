import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLRRRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(8, 6), (8, 7), (8, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
