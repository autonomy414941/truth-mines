import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLRLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(15, 3), (15, 4), (15, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
