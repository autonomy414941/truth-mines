import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRLRLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(10, 9), (10, 10), (11, 0)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
