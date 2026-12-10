import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRLRRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(11, 1), (11, 2), (11, 3), (11, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
