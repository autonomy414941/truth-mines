import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_symm_Alpha_ok :
    checkBwSymmBlockBatch 1229 trigesimalPrimarySepByA trigesimalPrimarySymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
