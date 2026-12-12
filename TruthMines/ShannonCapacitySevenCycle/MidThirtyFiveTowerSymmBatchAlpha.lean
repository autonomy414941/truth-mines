import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem midThirtyFiveTower_symm_Alpha_ok :
    checkBwSymmBlockBatch 386 midThirtyFiveTowerSepByA midThirtyFiveTowerSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
