import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRLLLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(16, 16), (17, 0), (17, 1), (17, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
