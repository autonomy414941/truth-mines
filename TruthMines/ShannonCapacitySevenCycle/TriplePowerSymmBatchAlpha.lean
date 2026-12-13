import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TriplePowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.TriplePowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem triplePower_symm_Alpha_ok :
    checkBwSymmBlockBatch 479 triplePowerSepByA triplePowerSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
