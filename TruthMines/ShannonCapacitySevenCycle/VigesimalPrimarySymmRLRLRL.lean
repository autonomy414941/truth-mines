import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLRLRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(15, 9), (15, 10), (15, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
