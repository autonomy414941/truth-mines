import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLLLLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(13, 7), (13, 8), (13, 9)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
