import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLLLRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(14, 2), (14, 3), (14, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
