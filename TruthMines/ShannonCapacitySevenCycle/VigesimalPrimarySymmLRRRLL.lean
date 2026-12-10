import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRRRLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(12, 8), (12, 9), (12, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
