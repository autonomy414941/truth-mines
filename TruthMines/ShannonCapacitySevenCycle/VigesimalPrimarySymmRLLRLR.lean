import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLLRLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(14, 8), (14, 9), (14, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
