import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRLLLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(16, 13), (16, 14), (16, 15)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
