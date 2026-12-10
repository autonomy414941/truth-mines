import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRRLLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(11, 8), (11, 9), (11, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
