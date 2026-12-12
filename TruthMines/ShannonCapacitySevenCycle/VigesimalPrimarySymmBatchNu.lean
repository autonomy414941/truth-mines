import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_Nu_ok :
    checkBwSymmBlockBatch 4728 vigesimalPrimarySepByA vigesimalPrimarySymmBlocks_Nu = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
