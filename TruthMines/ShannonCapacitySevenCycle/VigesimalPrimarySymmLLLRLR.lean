import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLLRLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(5, 0), (5, 1), (5, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
