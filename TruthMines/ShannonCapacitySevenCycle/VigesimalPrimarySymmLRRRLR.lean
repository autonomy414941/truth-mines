import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRRRLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(12, 11), (12, 12), (13, 0)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
