import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLRLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(15, 0), (15, 1), (15, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
