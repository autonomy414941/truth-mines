import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRLRLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(17, 9), (17, 10), (17, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
