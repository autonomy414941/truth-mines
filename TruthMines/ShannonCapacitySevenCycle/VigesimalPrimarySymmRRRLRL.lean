import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRRLRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(18, 9), (18, 10), (18, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
