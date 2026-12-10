import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRLLRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(17, 3), (17, 4), (17, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
