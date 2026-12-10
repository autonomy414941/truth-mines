import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLLRRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(14, 11), (14, 12), (14, 13)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
