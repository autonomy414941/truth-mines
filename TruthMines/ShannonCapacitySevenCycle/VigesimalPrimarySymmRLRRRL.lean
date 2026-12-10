import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLRRRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(16, 6), (16, 7), (16, 8), (16, 9)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
