import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLRLRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(7, 5), (7, 6), (7, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
