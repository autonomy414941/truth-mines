import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRRLRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(12, 2), (12, 3), (12, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
