import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRLRRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(17, 15), (17, 16), (17, 17)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
