import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLLLRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(13, 13), (14, 0), (14, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
