import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRLRLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(17, 12), (17, 13), (17, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
