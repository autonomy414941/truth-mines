import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLRRRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(16, 5), (16, 6), (16, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
