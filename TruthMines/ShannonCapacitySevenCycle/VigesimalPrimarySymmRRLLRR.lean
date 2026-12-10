import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRLLRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(17, 6), (17, 7), (17, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
