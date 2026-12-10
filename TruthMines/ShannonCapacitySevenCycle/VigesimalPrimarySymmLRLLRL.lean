import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRLLRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(9, 9), (10, 0), (10, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
