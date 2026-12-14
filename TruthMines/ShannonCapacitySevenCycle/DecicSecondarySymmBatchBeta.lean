import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicSecondaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.DecicSecondaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicSecondary_symm_Beta_ok :
    checkBwSymmBlockBatch 1309 decicSecondarySepByA decicSecondarySymmBlocks_Beta = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
