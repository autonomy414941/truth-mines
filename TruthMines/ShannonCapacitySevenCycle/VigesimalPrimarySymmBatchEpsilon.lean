import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_Epsilon_ok :
    checkBwSymmBlockBatch 4728 vigesimalPrimarySepByA vigesimalPrimarySymmBlocks_Epsilon = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
