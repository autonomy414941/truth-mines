import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLLRLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(14, 5), (14, 6), (14, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
