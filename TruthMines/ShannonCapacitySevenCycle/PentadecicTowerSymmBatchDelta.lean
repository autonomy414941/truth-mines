import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_Delta_ok :
    checkBwSymmBlockBatch 4892 pentadecicTowerSepByA pentadecicTowerSymmBlocks_Delta = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
