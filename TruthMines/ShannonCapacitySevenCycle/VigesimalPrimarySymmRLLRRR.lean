import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLLRRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(14, 14), (15, 0), (15, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
