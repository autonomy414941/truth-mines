import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRLLRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(10, 2), (10, 3), (10, 4), (10, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
