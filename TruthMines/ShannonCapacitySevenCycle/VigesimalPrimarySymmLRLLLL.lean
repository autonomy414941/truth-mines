import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRLLLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(9, 3), (9, 4), (9, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
