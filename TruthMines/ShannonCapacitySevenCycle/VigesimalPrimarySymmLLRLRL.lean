import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLRLRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(7, 2), (7, 3), (7, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
