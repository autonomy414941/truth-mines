import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRRLLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(11, 11), (12, 0), (12, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
